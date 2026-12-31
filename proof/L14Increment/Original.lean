import L14Increment.ActualGap

/-! Independent elimination of the original spectral witness. All conclusions below
    use one law, one exponent, one eigenfunction and one extension. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.SpectralV11
universe v

def EverySolution (K : Law) (α γ : ℝ) : Prop :=
  ∀ (i : Option Stable.Index), α = orderedAlpha i →
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {G : Filtration ℝ≥0 m} [G.IsRightContinuous] [G.IsComplete P]
      {μ : FM} {X : Paths.Process Ω}, orderedWeak i γ P G μ X →
    (∀ t, Shift.Transition P G X t (K t)) ∧
    (∀ b ∈ Ioc (0:ℝ) 1, P.map (fun ω => focus b (powerIndex α γ) 0 (X (1-b).toNNReal ω)) =
      full K (powerIndex α γ) b μ) ∧
    (∀ t : ℝ≥0, 0 < t → ∃ u : Ω → ℝ → ℝ≥0,
      (∀ x, Measurable fun ω => u ω x) ∧
      ∀ᵐ ω ∂P, Continuous (u ω) ∧ (X t ω : Measure ℝ) = Paths.densityMeasure (u ω)) ∧
    ∀ u : Ω → ℝ → ℝ≥0,
      (∀ᵐ ω ∂P, Continuous (u ω) ∧ (X 1 ω : Measure ℝ) = Paths.densityMeasure (u ω)) →
      P.real {ω | (frontier {x | u ω x = 0} ∩ Ioo (-1) 1).Nonempty} = HOne K μ

theorem every {K : Law} {α γ : ℝ} (hg : 1/α ≤ γ ∧ γ < 1)
    (uniq : ∀ J, actualLaw.{v} J α γ → J = K) (fam : ZoomBridge.OriginalFamily.{v} K α γ) :
    EverySolution.{v} K α γ := by
  intro i e Ω m P pr G rc cp μ X sol
  obtain ⟨trans,law⟩ := fam i e sol
  subst α
  obtain ⟨mx,map,_⟩ := ZoomBridge.original_law hg sol 1
  rw [uniq _ (ordered_actual.{v} (i := i) hg)] at map
  refine ⟨trans,law,?_,?_⟩
  · cases i with
    | none =>
      obtain ⟨_,_,w⟩ := sol
      exact (SHEClosed.Actual.Regularity.gaussian_paths w).fixed
    | some a =>
      obtain ⟨_,_,w⟩ := sol
      exact (SHEClosed.Actual.Regularity.stable_paths w).fixed
  · intro u reg
    have e : {ω | (frontier {x | u ω x = 0} ∩ Ioo (-1) 1).Nonempty} =ᵐ[P]
        X 1 ⁻¹' unitBoundary := by
      filter_upwards [reg] with ω h
      change _ ↔ ((lateBoundary (X 1 ω) ∩ Ioo (-1) 1).Nonempty)
      rw [lateBoundary_eq h.1 h.2]
    rw [HOne,← map,measureReal_def,measureReal_def,Measure.map_apply mx unitBoundary_meas]
    exact congrArg ENNReal.toReal (measure_congr e)

def Access (K : Law) (k : ℝ) : Prop :=
  ∀ c ∈ Ioo (0:ℝ) (1/16), ∀ A : ℝ, 0 < A → (region A).Nonempty →
    ∀ (m : ℕ) (g : Fin m → ℝ → ℝ), (∀ i, Gaussian.IsTest (g i)) →
    ∀ ε : ℝ, 0 < ε → ∀ δ : Fin m → ℝ, (∀ i, 0 < δ i) →
    ∀ O : Set FM, {η | |Unified.Local17.Physical.moment η 128 - Unified.Local17.Physical.moment Group12.Ratio.atom.val 128| < ε ∧
      ∀ i, |Gaussian.pair η (g i) - Gaussian.pair Group12.Ratio.atom.val (g i)| < δ i} ⊆ O →
      0 < ⨅ μ : ↥(region A), (full K k c μ.val).real O

theorem access {K : Law} {α γ : ℝ} (a : actualLaw.{0} K α γ) :
    Access K (powerIndex α γ) := by
  intro c hc A hA ne m g test ε he δ hd O sub
  exact ZoomAccess.zoom_access_of_subset a hc hA ne _ Group12.Ratio.atom.property g test ε he δ hd O sub

def IndicatorAccess (K : Law) (k : ℝ) : Prop :=
  ∀ c ∈ Ioo (0:ℝ) (1/16), ∀ A : ℝ, 0 < A → (region A).Nonempty →
    ∀ {ι : Type v} [Finite ι] (g : ι → ℝ → ℝ), (∀ i, Gaussian.IsTest (g i)) →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ι → ℝ, (∀ i, 0 < δ i) →
    let O : Set FM := {η | |Unified.Local17.Physical.moment η 128 - Unified.Local17.Physical.moment Group12.Ratio.atom.val 128| < ε ∧
      ∀ i, |Gaussian.pair η (g i) - Gaussian.pair Group12.Ratio.atom.val (g i)| < δ i}
    MeasurableSet O ∧
      0 < ⨅ μ : ↥(region A), readQ K focus k c (O.indicator (fun _ => (1:ℝ))) μ.val

theorem indicator_access {K : Law} {α γ : ℝ} (a : actualLaw.{0} K α γ) :
    IndicatorAccess.{v} K (powerIndex α γ) := by
  intro c hc A hA ne ι fi g test ε he δ hd O
  obtain ⟨_,_,hm,_,positive,_⟩ :=
    ZoomAccess.zoom_access_event a hc hA ne _ Group12.Ratio.atom.property g test ε he δ hd
  have mo : MeasurableSet O := hm
  refine ⟨mo,?_⟩
  have e (μ : FM) : readQ K focus (powerIndex α γ) c (O.indicator (fun _ => (1:ℝ))) μ =
      (full K (powerIndex α γ) c μ).real O := by
    rw [← full_read ((measurable_const (a := (1:ℝ))).indicator mo),act,integral_indicator mo,
      setIntegral_const,smul_eq_mul,mul_one]
  simp only [e]
  exact positive

def VagueContinuous (G : Measure ℝ → ℝ) : Prop :=
  ∀ L : ℝ,
    letI := R5B.levelMetric L
    Continuous (fun x : R5B.S L => G x.val)

theorem vague {G : Measure ℝ → ℝ} (h : Group12.Extension.Levels G) : VagueContinuous G := by
  intro L
  let := R5B.levelMetric L
  refine continuous_iff_seqContinuous.mpr ?_
  intro s x t
  exact h L s x ((R5B.vague_level_metric_equiv L s x).mp t)

def Bounds (K : Law) (k ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ) : Prop :=
  ρ ∈ Ioo (0:ℝ) (1/2) ∧ @Measurable FM ℝ (borel FM) inferInstance F ∧
  F 0 = 0 ∧ (∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ) ∧
  (⨆ μ : State, F μ.val / wide μ.val) = 1 ∧
  (∀ L : ℝ, 0 < L → (region L).Nonempty →
    0 < sInf (F '' region L) ∧ 0 < sInf (HOne K '' region L)) ∧
  (∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
    Integrable F (full K k b μ) ∧ Integrable wide (full K k b μ) ∧
    Integrable Group12.Ratio.testJ (full K k b μ) ∧
    readQ K focus k b F μ = b ^ ρ * F μ) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b wide μ ≤ C * b^ρ * wide μ) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ μ, HOne K μ ≤ C * wide μ) ∧
  (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ b ∈ Ioc (0:ℝ) 1,
    l * b^ρ ≤ readQ K focus k b Group12.Ratio.testJ Group12.Ratio.atom.val ∧
    readQ K focus k b Group12.Ratio.testJ Group12.Ratio.atom.val ≤ u * b^ρ) ∧
  (∀ D : ℝ, 128 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable (Group12.otherWeight D l m) (full K k b μ) ∧
      readQ K focus k b (Group12.otherWeight D l m) μ ≤
      C * b^ρ * (wide μ + Group12.otherWeight D l m μ)) ∧
  (∀ μ : FM, G μ.toMeasure = F μ) ∧ VagueContinuous G ∧
  (∃ R : ℝ, 0 ≤ R ∧ ∀ μ ν, |F μ - F ν| ≤ R *
    (1 + Unified.Local17.Physical.moment μ 128 + Unified.Local17.Physical.moment ν 128) ^ (1/2:ℝ) * Unified.Local17.Physical.moment (variation μ ν) 128 ^ (1/8:ℝ)) ∧
  Access K k ∧
  (∃ b M : ℝ, b ∈ Ioo (0:ℝ) 1 ∧ b = (1/2:ℝ)^10 ∧ 0 < M ∧
    ∀ μ, (region M)ᶜ.indicator (readQ K focus k b wide) μ ≤ b^(3/2:ℝ) * wide μ) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (1/2:ℝ) 1, ∀ μ : FM,
    Integrable (fun ν => F ν ^ 2) (full K k b μ) ∧
    readQ K focus k b (fun ν => F ν ^ 2) μ ≤ C * wide μ ^ 2)

theorem bounds {K : Law} {α γ ρ : ℝ} {F : FM → ℝ} {G : Measure ℝ → ℝ}
    (w : Group12.PaperWitness.{v} α γ K ρ F G) :
    Bounds K (powerIndex α γ) ρ F G := by
  obtain ⟨a,_,_,common,norm,dyadic,agrees,levels,prices⟩ := w
  obtain ⟨r,m,z,dom,_,pos,eig,holder,square,upper,returns,off,hit,low,_⟩ := common
  have hh : ZoomHits.H K 1 = HOne K := by
    funext μ
    rw [ZoomHits.H,HOne,Theory11.SpectralCover.driver_unit_many]
  rw [hh] at hit low
  refine ⟨r,?_,z,dom,norm,?_,?_,upper,hit,returns,?_,agrees,vague levels,holder,access a,?_,square⟩
  · rw [← giry_eq_weak]
    exact m
  · intro L hl ne
    obtain ⟨c,hc,bd⟩ := pos L hl
    have e : lateBox L = region L := by ext μ; exact and_comm
    refine ⟨hc.trans_le (le_csInf (ne.image F) ?_),?_⟩
    · rintro _ ⟨μ,hμ,rfl⟩
      exact bd μ hμ
    · have l := low L hl
      rw [e] at l
      exact l ne
  · intro b hb μ
    have i := Group12.Ratio.wide_int a b hb μ
    exact ⟨i.mono_nonneg m.aestronglyMeasurable (ae_of_all _ fun x => (dom x).1)
      (ae_of_all _ fun x => (dom x).2),i,Group12.Ratio.testJ_int a b hb μ,eig b hb μ⟩
  · intro D hd
    obtain ⟨C,hC,price⟩ := prices D hd
    obtain ⟨_,_,_,_,_,_,step⟩ := Group12.actual_one_step_family a D hd
    exact ⟨C,hC,fun l hl m hm b hb μ => ⟨(step l hl m hm).1 b hb μ,price l hl m hm b hb μ⟩⟩
  · obtain ⟨M,hm,h⟩ := off
    refine ⟨(1/1024 : ℝ),M,by constructor <;> norm_num,dyadic,hm,fun μ => ?_⟩
    by_cases hx : μ ∈ region M
    · rw [indicator_of_notMem (show μ ∉ (region M)ᶜ from fun h => h hx)]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Group12.Ratio.wide_nn _)
    · rw [indicator_of_mem (show μ ∈ (region M)ᶜ from hx)]
      exact h μ hx

theorem original {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      actualLaw.{0} K α γ ∧ (∀ J, actualLaw.{v} J α γ → J = K) ∧
      EverySolution.{v} K α γ ∧ Bounds K (powerIndex α γ) ρ F G ∧
      IndicatorAccess.{v} K (powerIndex α γ) ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,ρ,F,G,w,sm⟩ := L14Increment.strict_spectrum.{v} ha hg
  exact ⟨K,ρ,F,G,w.1,w.2.1,every hg w.2.1 w.2.2.1,bounds w,indicator_access w.1,sm⟩

theorem fixed {γ : ℝ} (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} (orderedAlpha i) γ K ρ F G ∧
      EverySolution.{v} K (orderedAlpha i) γ ∧ Bounds K k ρ F G ∧
      IndicatorAccess.{v} K k ∧ L14Increment.rigidData.{v} i hg ρ F ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K k b := by
  intro K k
  obtain ⟨ρ,F,G,w,r,sm⟩ := L14Increment.strict_fixed.{v} i hg
  exact ⟨ρ,F,G,w,every hg w.2.1 w.2.2.1,bounds w,indicator_access w.1,r,sm⟩

end SHEUnified.SpectralV11
end
#check @SHEUnified.SpectralV11.original
#print axioms SHEUnified.SpectralV11.original
#check @SHEUnified.SpectralV11.fixed
#print axioms SHEUnified.SpectralV11.fixed
