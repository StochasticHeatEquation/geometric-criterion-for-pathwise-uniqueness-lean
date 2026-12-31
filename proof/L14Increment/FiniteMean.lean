import L14Increment.Averages
import L14Increment.StageJoint
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage

def bounded (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r : ℝ) (t : ℝ) (ω : Base i) :=
  cap (R.test n f r t.toNNReal ω)

theorem bounded_test (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r : ℝ) :
    ProcessTest (bounded R n f r) :=
  ⟨continuous_cap.measurable.comp (stage_joint R n f r),fun _ _ => cap_mem _⟩

theorem finite_mean (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe)
    {s : ℝ≥0} {a b : ℝ} (hs : (s:ℝ) < a) (hab : a < b) (hb : b < r)
    (hn : b < ((n+2:ℕ):ℝ)) {A : Set (Base i)} (ha : MeasurableSet[past i s] A) :
    ∫ ω in A, mean (bounded R n f r) a b ω ∂law i = ∫ ω in A, R.test n f r s ω ∂law i := by
  apply (bounded_test R n f r).fixed (law i) A hab
  intro d hd
  have hsd : (s:ℝ) < d := hs.trans hd.1
  have ed := Real.coe_toNNReal d (s.coe_nonneg.trans hsd.le)
  have hst : s ≤ d.toNNReal := NNReal.coe_le_coe.mp (hsd.le.trans_eq ed.symm)
  have ht : d.toNNReal < ((n+2:ℕ):ℝ≥0) := by
    rw [← NNReal.coe_lt_coe,ed,NNReal.coe_natCast]
    exact hd.2.trans_lt hn
  have hr : (d.toNNReal:ℝ) < r := by rw [ed]; exact hd.2.trans_lt hb
  refine Eq.trans ?_ (R.test_event n f hr ht hst ha)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (R.test_bound n f hr ht)] with ω h
  have nonneg : 0 ≤ R.test n f r d.toNNReal ω := (Real.exp_pos _).le
  exact cap_eq ⟨nonneg,(le_abs_self _).trans h⟩

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.bounded_test
#print axioms SHEUnified.L14Increment.Passage.finite_mean
