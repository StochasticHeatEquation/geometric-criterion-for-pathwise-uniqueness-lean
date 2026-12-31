import Unified.BiasedShift.Grid

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α γ D : ℝ} {r s δ : ℝ≥0}
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ μUpper : FiniteMeasure ℝ}
  {c : Scheme α} {d : Driver P F α}

def normalizedMax (X : Paths.Process Ω) (r s δ : ℝ≥0) (α γ D : ℝ) (ω : Ω) :=
  ⨆ q : Icc (0:ℝ≥0) δ, ENNReal.ofReal |normalizedInc X r s α γ D q.val ω|

theorem failure_eq_sup {F₀ : ℝ} (hF : 1 ≤ F₀) (hδ : 0 < δ) (R : ℝ≥0 → Ω → ℝ → ℝ) :
    failure X r s δ α γ D F₀ R =
      {ω | ENNReal.ofReal (level α γ F₀ δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal)) <
        normalizedMax X r s δ α γ D ω} := by
  ext ω
  let l := level α γ F₀ δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal)
  have hl : 0 < l := level_pos hF (show 0 < (δ:ℝ) from hδ)
    (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  change (∃ q ≤ δ, l < |normalizedInc X r s α γ D q ω|) ↔ ENNReal.ofReal l <
    ⨆ q : Icc (0:ℝ≥0) δ, ENNReal.ofReal |normalizedInc X r s α γ D q.val ω|
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨q,hq,hv⟩
    exact ⟨⟨q,bot_le,hq⟩,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).2 hv⟩
  · rintro ⟨q,hq⟩
    exact ⟨q.val,q.property.2,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).1 hq⟩

theorem resultC_nonneg {α γ C : ℝ} (hC : 0 ≤ C) : 0 ≤ resultC α γ C := by
  unfold resultC tailFactor commonPref pref
  have hn := normC_pos
  have hc := capConstant_pos α γ
  positivity

theorem event_measure_to_conditional {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : Set Ω} (hS : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ G : Set Ω, MeasurableSet[F r] G → Q (G ∩ S) ≤ ENNReal.ofReal a * Q G) :
    Q[S.indicator (1 : Ω → ℝ) | F r] ≤ᵐ[Q] fun _ => a := by
  apply Unified.Local18.Backward.cond_of_events (F.le r) ((integrable_const (1:ℝ)).indicator hS)
    (integrable_const a) measurable_const
  intro G hG
  rw [setIntegral_indicator hS,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
  have hfin : ENNReal.ofReal a*Q G ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have he := ENNReal.toReal_mono hfin (hbound G hG)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at he
  simpa [measureReal_def,mul_comm,inter_comm] using he

theorem biased_shift_conditional_probability (h : Range α γ)
    (hx : SchemePath d c γ μUpper Y v) (hy : SchemePath d c γ μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ))
    {m : ℝ} (hm : 0 < m) (he : (μUpper.mass:ℝ)-(μ.mass:ℝ)=m)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : CompensatedTail d (Bias.law P (ratio Y X m) 2) (relativeScheme c γ Y X v u) C)
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) {F₀ : ℝ} (hF : 1 ≤ F₀) :
    let Q := Bias.law P (ratio Y X m) 2
    let R := relativeScheme c γ Y X v u
    Q[(failure X r s δ α γ D F₀ R).indicator (1:Ω → ℝ) | F r] ≤ᵐ[Q]
      (fun _ => resultC α γ C*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)) := by
  intro Q R
  obtain ⟨hprob,hQ,_⟩ := scheme_biased_mass hx hy ho hm he 2
  letI : IsProbabilityMeasure Q := hprob
  obtain ⟨_,_,hy'⟩ := Window05.original_inputs hy
  have hR := relativeScheme_pred hx hy
  have hDlt : (δ:ℝ) < D := by linarith
  have hgrid := gridFailure_meas (α:=α) (γ:=γ) (r:=r) hy'.adapted hs hDlt hR F₀
  have hae := failure_grid_ae (r:=r) (α:=α) (γ:=γ) hs hDlt hy hQ R F₀
  let a := resultC α γ C*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)
  have ha : 0 ≤ a := by unfold a; have := resultC_nonneg (α:=α) (γ:=γ) hC; positivity
  have hbound : ∀ G : Set Ω, MeasurableSet[F r] G →
      Q (G ∩ gridFailure X r s δ α γ D F₀ R) ≤ ENNReal.ofReal a * Q G := by
    intro G hG
    have hGae : (G ∩ failure X r s δ α γ D F₀ R) =ᵐ[Q] (G ∩ gridFailure X r s δ α γ D F₀ R) :=
      hae.mono fun ω hω => ⟨fun hw => ⟨hw.1,hω.mp hw.2⟩, fun hw => ⟨hw.1,hω.mpr hw.2⟩⟩
    rw [← measure_congr hGae]
    exact biased_shift_actual_pair_conditional h hx hy ho hm he hC hTail hs hδ hδ' hT hD hD' hF hG
  have hh := event_measure_to_conditional (F:=F) (r:=r) hgrid ha hbound
  have hIeq : (failure X r s δ α γ D F₀ R).indicator (1 : Ω → ℝ) =ᵐ[Q]
      (gridFailure X r s δ α γ D F₀ R).indicator (1 : Ω → ℝ) := by
    filter_upwards [hae] with ω hw
    by_cases hω : ω ∈ failure X r s δ α γ D F₀ R
    · rw [indicator_of_mem hω,indicator_of_mem (hw.mp hω)]
    · rw [indicator_of_notMem hω,indicator_of_notMem (fun hn => hω (hw.mpr hn))]
  exact (condExp_congr_ae hIeq).le.trans hh

#print axioms biased_shift_conditional_probability
#print axioms failure_eq_sup
end Unified.BiasedShift
