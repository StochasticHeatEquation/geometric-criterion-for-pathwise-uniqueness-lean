import Unified.ResolvePoissonStop

/-! Normalized Poisson exponentials are local martingales. A pathwise cost cap
turns the stopped exponential into a true martingale. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
open Laplace

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsRightContinuous] in
private theorem initial (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    {t : ℝ≥0} {K : ℝ≥0∞} (hk : K ≠ ∞) (hb : ∀ᵐ ω ∂P, spent a g ω t ≤ K)
    {B : Set Ω} (hB : MeasurableSet[F 0] B) :
    (∫ ω in B, Laplace.density a g I t ω ∂P) = P.real B := hi.laplace hn hk hb hB

theorem Compensated.laplace_stopped (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {K : ℝ≥0∞} (hk : K ≠ ∞) (hb : ∀ᵐ ω ∂P, spent a g ω (τ ω) ≤ K) :
    Martingale (fun t ω => Laplace.density a g I (min (τ ω) t) ω) F P ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B →
      (∫ ω in B, Laplace.density a g I (min (τ ω) t) ω ∂P) = P.real B := by
  have hj := hi.sub (hi.after_stop hτ)
  have hn' (z) : 0 ≤ (g - (later τ).indicator g) z := by
    by_cases hz : z ∈ later τ <;> simp [hz,hn]
  have hb' (t) : ∀ᵐ ω ∂P, spent a (g - (later τ).indicator g) ω t ≤ K := by
    filter_upwards [hb] with ω hw
    rw [spent_stop]
    exact (spent_mono a g ω (min_le_left _ _)).trans hw
  have he : Laplace.density a (g - (later τ).indicator g)
      (I - fun t ω => I t ω - I (min (τ ω) t) ω) =
      fun t ω => Laplace.density a g I (min (τ ω) t) ω := by
    ext t ω
    simp only [Laplace.density,Pi.sub_apply,sub_sub_cancel,area_stop]
  change (fun Z : ℝ≥0 → Ω → ℝ => Martingale Z F P ∧ ∀ t (B : Set Ω),
    MeasurableSet[F 0] B → (∫ ω in B, Z t ω ∂P) = P.real B)
    (fun t ω => Laplace.density a g I (min (τ ω) t) ω)
  rw [← he]
  exact ⟨hj.laplace_martingale hn' (fun t => ⟨K,hk,hb' t⟩),
    fun t _ hB => initial hj hn' hk (hb' t) hB⟩

theorem Compensated.laplace_costStop (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (n : ℕ) :
    Martingale (fun t ω => Laplace.density a g I (min (costStop a g n ω) t) ω) F P ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B →
      (∫ ω in B, Laplace.density a g I (min (costStop a g n ω) t) ω ∂P) = P.real B :=
  hi.laplace_stopped hn (costStop_stop hi.predictable a n) (ENNReal.natCast_ne_top n)
    (ae_of_all _ (costStop_bound a g n))

theorem Compensated.laplace_local (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z) :
    Locally (fun Z => Martingale Z F P) F (Laplace.density a g I) P := by
  refine ⟨_,costStop_localizes hi.predictable hi.localCost,fun n => ?_⟩
  let τ := costStop a g n
  let S := {ω | (⊥ : WithTop ℝ≥0) < ↑(τ ω)}
  have hs : MeasurableSet[F 0] S := (costStop_stop hi.predictable a n).measurableSet_gt 0
  let Z := Laplace.density a g I
  have he : stoppedProcess (fun i => S.indicator (Z i)) (fun ω => (τ ω : WithTop ℝ≥0)) =
      fun t => S.indicator (fun ω => Z (min (τ ω) t) ω) := by
    ext t ω
    simp only [stoppedProcess,← WithTop.coe_min,min_comm t (τ ω)]
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw,indicator_of_mem hw]; rfl
    · rw [indicator_of_notMem hw,indicator_of_notMem hw]
  rw [he]
  have hm := (hi.laplace_costStop hn n).1
  refine ⟨fun t => (hm.stronglyAdapted t).indicator (F.mono bot_le _ hs),?_⟩
  intro s t hst
  exact (condExp_indicator (hm.integrable t) (F.mono bot_le _ hs)).trans
    (hm.condExp_ae_eq hst).indicator

end Unified.Stable
#print axioms Unified.Stable.Compensated.laplace
#print axioms Unified.Stable.Compensated.laplace_event
#print axioms Unified.Stable.Compensated.laplace_martingale
#print axioms Unified.Stable.Compensated.laplace_stopped
#print axioms Unified.Stable.Compensated.laplace_costStop
#print axioms Unified.Stable.Compensated.laplace_local
