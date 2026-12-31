import Unified.Local20.CapPrior

/-! Transfer a predictable formula to simultaneous marks. This includes
the jump coefficient before any insertion scheduled for that same time. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) (k : Cut)
    {H V : ℝ≥0 → Ω → ℝ → ℝ} {n : ℕ} {τ : Fin n → Ω → WithTop ℝ≥0}
    {η : Fin n → Ω → FiniteMeasure ℝ}

theorem congr_atoms (p : PredictableField F H) (pv : PredictableField F V)
    (h : ∀ᵐ ω ∂P, view H ω =ᵐ[slab] view V ω) :
    ∀ᵐ ω ∂P, ∀ z : Point, D.N ω {z} ≠ 0 → z ∈ band k → z.1 ∈ Ioc (0:ℝ≥0) 1 →
      H z.1 ω z.2.1 = V z.1 ω z.2.1 := by
  let Y := fun s ω y => -|H s ω y - V s ω y|
  have py : PredictableField F Y := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (continuous_abs.measurable.comp (Measurable.sub p pv)).neg
  have hy : Positive P (view Y) := by
    filter_upwards [h] with ω hw
    filter_upwards [hw] with y he
    change 0 ≤ -|view H ω y - view V ω y|
    simp [he]
  filter_upwards [positive_atoms D k py hy] with ω hw z ha hb ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (neg_nonneg.mp (hw z ha hb ht)))

def withPrior (V : ℝ≥0 → Ω → ℝ → ℝ) (τ : Fin n → Ω → WithTop ℝ≥0)
    (η : Fin n → Ω → FiniteMeasure ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
  V s ω x + ∑ i, earlier (τ i) (η i) s ω x

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem withPrior_pred (pv : PredictableField F V) (ht : ∀ i, IsStoppingTime F (τ i))
    (hm : ∀ i, Measurable[(ht i).measurableSpace] (η i)) :
    PredictableField F (withPrior V τ η) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.add pv (Finset.measurable_fun_sum Finset.univ (fun i _ => earlier_pred (ht i) (hm i)))

theorem marks_before_insert (p : PredictableField F H) (pv : PredictableField F V)
    (ht : ∀ i, IsStoppingTime F (τ i))
    (hm : ∀ i, Measurable[(ht i).measurableSpace] (η i))
    (h : ∀ᵐ ω ∂P, view H ω =ᵐ[slab] view (withPrior V τ η) ω) :
    ∀ᵐ ω ∂P, ∀ z : Point, D.N ω {z} ≠ 0 → z ∈ band k → z.1 ∈ Ioc (0:ℝ≥0) 1 →
      H z.1 ω z.2.1 = V z.1 ω z.2.1 +
        ∑ i ∈ Finset.univ.filter (fun i => τ i ω < (z.1 : WithTop ℝ≥0)),
          HeatStart.evolve (η i ω) (z.1 - (τ i ω).untopA : ℝ) z.2.1 := by
  filter_upwards [congr_atoms D k p (withPrior_pred pv ht hm) h] with ω hw z ha hb hz
  rw [hw z ha hb hz,withPrior,Finset.sum_filter]
  simp only [earlier,prior,Real.toNNReal_coe]

end Unified.Local20.Cap
