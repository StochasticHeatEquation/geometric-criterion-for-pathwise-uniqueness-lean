import StoppedRead
import Unified.ResolvePoisson

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

open Unified.Stable Unified.Stable.Laplace
variable [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {N : MarkedPRM α P F} {g : Ω × Stable.Point → ℝ}
    {I : ℝ≥0 → Ω → ℝ} {G : ℝ → Ω → ℝ}

/-- The true martingales come from the original compensated PRM. The
remaining identity is pathwise, prior to taking any expectation. -/
def RatePast.local_of_prm (hp : RatePast F p)
    (ha : ∀ᵐ ω ∂P, IntegrableOn (fun u => p u ω) (Ioc 0 T))
    (hg : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ G t ω)
    (hi : Compensated N g I) (hn : ∀ z, 0 ≤ g z) (c : ℝ)
    (he : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, G t ω + (∫ u in Ioc 0 t, p u ω) =
      c + I t.toNNReal ω + area α g t.toNNReal ω) :
    LocalExp P F p (fun t ω => Real.exp (-G t ω)) T := by
  let M := fun (n : ℕ) (t : ℝ≥0) (ω : Ω) =>
    Real.exp (-c) * Laplace.density α g I (min (costStop α g n ω) t) ω
  have hm (n : ℕ) : Martingale (M n) F P :=
    (hi.laplace_costStop hn n).1.smul (Real.exp (-c))
  have hc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T ≤ (costStop α g n ω : ℝ) := by
    filter_upwards [Local16.cost_cover hi T.toNNReal] with ω hw
    filter_upwards [hw] with n h
    exact Real.le_coe_toNNReal T |>.trans (NNReal.coe_le_coe.mpr h)
  refine hp.local_of_stopped ha hg (costStop α g) (costStop_stop hi.predictable α) hc M hm
    (fun n => ae_of_all _ fun ω s => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
  intro n t ht
  filter_upwards [he] with ω hw
  let u := costStop α g n ω
  have h : min t (u : ℝ) ∈ Icc 0 T :=
    ⟨le_min ht.1 u.coe_nonneg,(min_le_left _ _).trans ht.2⟩
  have h' := hw _ h
  have hu : (min t (u : ℝ)).toNNReal = min u t.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ h.1,NNReal.coe_min,Real.coe_toNNReal _ ht.1,min_comm]
  rw [hu] at h'
  change Real.exp (-c) * Laplace.density α g I (min u t.toNNReal) ω =
    Real.exp (-G (min t (u : ℝ)) ω - ∫ z in Ioc 0 (min t (u : ℝ)), p z ω)
  rw [Laplace.density,← Real.exp_add]
  congr 1
  linarith

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.RatePast.local_of_prm
#print axioms Unified.Theory13.DC30.RatePast.local_of_prm
