import Unified.DotTakeover.ShortRatios.ZoomBridge.ShortAll

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.ZoomBridge
universe v

variable {α γ b c : ℝ} {i : Option Stable.Index} {K : Law}
  {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {μ : FM} {X : Paths.Process Ω}

def sample (k c : ℝ) (X : Paths.Process Ω) (ω : Ω) :=
  focus c k 0 (X (1-c).toNNReal ω)

theorem sample_set (k : ℝ) (hc : 0 < c) (X : Paths.Process Ω) (ω : Ω)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (sample k c X ω).toMeasure A =
      ENNReal.ofReal (c^(-k-1/2)) *
      (X (1-c).toNNReal ω).toMeasure ((fun z => Real.sqrt c * z) '' A) := by
  have hp := (Real.sqrt_pos.mpr hc).ne'
  have e : (fun z : ℝ => (z-0)/Real.sqrt c) ⁻¹' A = (fun z => Real.sqrt c*z) '' A := by
    ext y
    simp only [mem_preimage,sub_zero]
    constructor
    · intro h
      exact ⟨y/Real.sqrt c,h,mul_div_cancel₀ _ hp⟩
    rintro ⟨x,hx,rfl⟩
    rw [mul_div_cancel_left₀ _ hp]
    exact hx
  change (ENNReal.ofReal (c^(-k-1/2)) •
    (X (1-c).toNNReal ω).toMeasure.map (fun z => (z-0)/Real.sqrt c)) A = _
  have mz : Measurable (fun z : ℝ => (z-0)/Real.sqrt c) := by fun_prop
  rw [smul_apply,smul_eq_mul,Measure.map_apply mz hA,e]

theorem sample_one (k : ℝ) (h : orderedWeak i γ P F μ X) :
    sample k 1 X =ᵐ[P] fun _ => μ := by
  have init : ∀ᵐ ω ∂P, X 0 ω = μ := by
    cases i with
    | none =>
      obtain ⟨_,_,s⟩ := h
      exact s.paths.initial
    | some a =>
      obtain ⟨_,_,s⟩ := h
      exact s.paths.initial
  filter_upwards [init] with ω hw
  apply Subtype.ext
  simp [sample,focus,hw]

theorem sample_law (fam : OriginalFamily.{v} K α γ) (hg : 1/α ≤ γ ∧ γ < 1)
    (ei : α = orderedAlpha i) (h : orderedWeak i γ P F μ X) (hc : c ∈ Ioc (0:ℝ) 1) :
    Measurable (sample (powerIndex α γ) c X) ∧
      P.map (sample (powerIndex α γ) c X) = full K (powerIndex α γ) c μ := by
  subst α
  exact ⟨(focus_meas _ _ _).comp (original_law hg h (1-c).toNNReal).1,
    (fam i rfl h).2 c hc⟩

/-- Constants are chosen before all solutions and starts. The probability
and both expectations are evaluated on the given filtered probability space. -/
theorem short_original (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex α γ
    (∃ C : ℝ, 0 < C ∧ ∀ c ∈ Icc b 1, ∀ i : Option Stable.Index, α = orderedAlpha i →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P F μ X →
        Integrable (fun ω => wide (sample k c X ω)^2) P ∧
          (∫ ω, wide (sample k c X ω)^2 ∂P) ≤ C * wide μ ^ 2) ∧
    (∀ L : ℝ, 0 < L → (region L).Nonempty → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ c ∈ Icc b 1, ∀ i : Option Stable.Index, α = orderedAlpha i →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P F μ X →
        μ ∈ region L → p ≤ P.real ((sample k c X) ⁻¹' region M)) ∧
    ∃ η C : ℝ, η ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧ ∀ i : Option Stable.Index, α = orderedAlpha i →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P F μ X →
        Integrable (fun ω => Unified.Local17.Physical.moment (sample k b X ω) 128) P ∧
          (∫ ω, Unified.Local17.Physical.moment (sample k b X ω) 128 ∂P) ≤
            C * Unified.Local17.Physical.moment μ 1 ^ (1-η) *
              Unified.Local17.Physical.moment μ 128 ^ η := by
  intro k
  obtain ⟨K,_,fam,r⟩ := short_all.{v} ha hg
  obtain ⟨⟨C,hC,sq⟩,hits,η,B,hη,hB,interp⟩ := r b hb
  refine ⟨⟨C+1,by linarith,?_⟩,?_,⟨η,B,hη,hB,?_⟩⟩
  · intro c hc i ei Ω m P pr F rt cp μ X h
    have mw : Measurable wide := by
      rw [← restore_V]
      exact restore_meas (measurable_weight my mz (1/4) 8)
    obtain ⟨ms,e⟩ := sample_law fam hg ei h ⟨hb.1.trans_le hc.1,hc.2⟩
    have g := sq c hc μ
    have m2 := (mw.pow_const (2:ℕ)).aestronglyMeasurable (μ := P.map (sample k c X))
    rw [← e,integrable_map_measure m2 ms.aemeasurable,integral_map ms.aemeasurable m2] at g
    exact ⟨g.1,g.2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · intro L hl ne
    obtain ⟨M,p,hm,hp,hit⟩ := hits L hl ne
    refine ⟨M,p,hm,hp,?_⟩
    intro c hc i ei Ω m P pr F rt cp μ X h hμ
    obtain ⟨ms,e⟩ := sample_law fam hg ei h ⟨hb.1.trans_le hc.1,hc.2⟩
    have g := hit c hc μ hμ
    rw [← e,map_measureReal_apply ms (region_meas M)] at g
    exact g
  · intro i ei Ω m P pr F rt cp μ X h
    obtain ⟨ms,e⟩ := sample_law fam hg ei h ⟨hb.1,hb.2.le⟩
    have g := interp μ
    have my' := (moment_meas (by norm_num : (0:ℝ) < 128)).aestronglyMeasurable
      (μ := P.map (sample k b X))
    rw [← e,integrable_map_measure my' ms.aemeasurable,integral_map ms.aemeasurable my'] at g
    exact g

end SHEUnified.ZoomBridge
end
#check @SHEUnified.ZoomBridge.sample_set
#print axioms SHEUnified.ZoomBridge.sample_set
#check @SHEUnified.ZoomBridge.sample_one
#print axioms SHEUnified.ZoomBridge.sample_one
#check @SHEUnified.ZoomBridge.sample_law
#print axioms SHEUnified.ZoomBridge.sample_law
#check @SHEUnified.ZoomBridge.short_original
#print axioms SHEUnified.ZoomBridge.short_original
