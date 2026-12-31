import Unified.RebaseState

/-! Localization of the actual regular conditional first moment. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}
    {ξ η : Ω → FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {B : Set Ω} {S : Type*} [MeasurableSpace S] {Z : Ω → S}

variable {t : ℝ≥0} {L n : ℕ} {ζ : ℝ} {R : ℝ≥0}

def sizeAt (n : ℕ) (ζ : ℝ) (μ : FiniteMeasure ℝ) :=
  holderSize n ζ (recoveredProfile μ)

theorem measurable_sizeAt (n : ℕ) (ζ : ℝ) : Measurable (sizeAt n ζ) :=
  (measurable_holderSize n ζ).comp measurable_recover

theorem event_bound_ae {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hg : g ≤ m)
    {A : Set Ω} (ha : MeasurableSet[g] A) {f : Ω → ℝ≥0∞} (hm : Measurable[g] f)
    (h : ∀ B : Set Ω, MeasurableSet[g] B → B ⊆ A → (∫⁻ ω in B, f ω ∂P) ≤ R * P B) :
    ∀ᵐ ω ∂P, ω ∈ A → f ω ≤ R := by
  let B := A ∩ {ω | (R:ℝ≥0∞) < f ω}
  have hb : MeasurableSet[g] B := ha.inter (measurableSet_lt measurable_const hm)
  have hz : P B = 0 := by
    by_contra hne
    have hlt := lintegral_strict_mono (f:=fun _ => (R:ℝ≥0∞))
      (μ:=P.restrict B) (mt Measure.restrict_eq_zero.mp hne)
      (hm.mono hg le_rfl).aemeasurable (by rw [setLIntegral_const]; finiteness)
      ((ae_restrict_mem (hg _ hb)).mono fun _ hx => hx.2)
    rw [setLIntegral_const] at hlt
    exact hlt.not_ge (h B hb inter_subset_left)
  filter_upwards [show Bᶜ ∈ ae P by simpa [mem_ae_iff] using hz] with ω hw ha'
  exact le_of_not_gt fun hh => hw ⟨ha',hh⟩

def delayLaw (X : Paths.Process Ω) (t : ℝ≥0) (P : Measure Ω) [IsProbabilityMeasure P]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    @Kernel Ω (FiniteMeasure ℝ) hτ.measurableSpace _ :=
  stateLaw hτ.measurableSpace P (path τ X t)

instance delayLaw_probability : IsMarkovKernel (delayLaw X t P hτ) :=
  stateLaw_probability

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem delayLaw_regular (ω : Ω) :
    delayLaw X t P hτ ω regularMeasures = 1 := stateLaw_regular ω

omit [F.IsRightContinuous] in
theorem delayLaw_restrict (h : RandomPaths P F γ ξ X u)
    (hf : Fixed (path τ X) P) (ht : 0 < t) (hb : MeasurableSet[hτ.measurableSpace] B) :
    (P.restrict B).map (path τ X t) = (P.restrict B).bind (delayLaw X t P hτ) := by
  have hp := h.restart hτ
  exact stateLaw_restrict hτ.measurableSpace_le ((hp.adapted t).mono ((filtration hτ).le _) le_rfl)
    (((hf.reading hp.adapted ht).2).mono fun ω he =>
      ⟨recoveredProfile _,(recoveredProfile _).continuous,he⟩) hb

omit [F.IsRightContinuous] in
theorem StoppedHolder.delayLaw_bound (h : StoppedHolder P F X t L n ζ R)
    (hp : RandomPaths P F γ ξ X u) (hf : Fixed (path τ X) P) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (X (τ ω) ω).mass ≤ (L:ℝ≥0) →
      (∫⁻ ν, sizeAt n ζ ν ∂delayLaw X t P hτ ω) ≤ R := by
  let K := delayLaw X t P hτ
  have hg := hτ.measurableSpace_le
  have hy := read_stopping hτ hp.adapted hp.cadlag
  have hm : Measurable[hτ.measurableSpace] (fun ω => ∫⁻ ν, sizeAt n ζ ν ∂K ω) :=
    (Measure.measurable_lintegral (measurable_sizeAt n ζ)).comp K.measurable
  have hA : MeasurableSet[hτ.measurableSpace] {ω | (X (τ ω) ω).mass ≤ (L:ℝ≥0)} := by
    have ha := measurableSet_le (Clock.measurable_mass.comp hy)
      (measurable_const (a:=((L:ℝ≥0):ℝ)))
    simpa only [Function.comp_apply,NNReal.coe_le_coe] using ha
  refine event_bound_ae hg hA hm ?_
  intro B hB hL
  have he := delayLaw_restrict hτ hp hf ht hB
  have hx := ((hp.restart hτ).adapted t).mono ((filtration hτ).le _) le_rfl
  rw [← Measure.lintegral_bind (K.measurable.mono hg le_rfl).aemeasurable
    (measurable_sizeAt n ζ).aemeasurable]
  unfold K
  rw [← he,lintegral_map (measurable_sizeAt n ζ) hx]
  exact h hτ B hB fun _ hw => hL hw

end Unified.Shift
