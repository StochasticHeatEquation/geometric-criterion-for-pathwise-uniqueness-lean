import L14Increment.Bound
import L14Increment.Meas
import L14Increment.Charge
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Local17.Physical Tight
set_option maxHeartbeats 170000
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

theorem admissible (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    Limit.Admissible (orderedAlpha i) γ :=
  ⟨(alpha_range i).1,(alpha_range i).2,hg.1,hg.2⟩

theorem in_range (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    γ ∈ Icc (0:ℝ) 1 := ⟨(admissible i hg).pos.le,hg.2.le⟩

abbrev Base (i : Option Stable.Index) := Source (source i)
abbrev law (i : Option Stable.Index) := sourceLaw (source i)
abbrev past (i : Option Stable.Index) := sourceFiltration (source i)

def Rows (i : Option Stable.Index) {γ : ℝ}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) (ν δ : FiniteMeasure ℝ) :=
  ∀ n : ℕ, {p : Control (past i) // Pair (row i n) (madeDriver (source i)) ν (ν+δ) (by omega) (in_range i hg)
    ((n+2:ℕ):ℝ≥0) p}

theorem rows_exist (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ν δ : FiniteMeasure ℝ) : Nonempty (Rows i hg ν δ) := by
  have e (n : ℕ) := finite_coupling i (k:=n+2) (by omega) (in_range i hg) ν δ ((n+2:ℕ):ℝ≥0)
  exact ⟨fun n => ⟨(e n).choose,(e n).choose_spec⟩⟩


namespace Rows
variable (R : Rows i hg ν δ)

def top (n : ℕ) : Paths.Field (Base i) :=
  stage (((row i n).turn (n+2) (R n).val).driver (madeDriver (source i)))
    (row i n).layer (ν+δ) (.power (α:=orderedAlpha i)) (by omega) (in_range i hg)

def low (_R : Rows i hg ν δ) (n : ℕ) : Paths.Field (Base i) :=
  stage (madeDriver (source i)) (row i n).layer ν (.power (α:=orderedAlpha i))
    (by omega) (in_range i hg)

def test (n : ℕ) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :=
  trial (row i n) γ ν (ν+δ) (R.top n) (R.low n) f r t

theorem test_meas (n : ℕ) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable (R.test n f r t) :=
  trial_meas (F:=past i) (row i n) γ ν (ν+δ) (x:=R.top n) (u:=R.low n)
    (stage_pred _ _ _ _ _ _) (stage_pred _ _ _ _ _ _) f r t

theorem test_bound (n : ℕ) (f : Resolve.Probe) (hr : (t:ℝ) < r) (ht : t < ((n+2:ℕ):ℝ≥0)) :
    ∀ᵐ ω ∂law i, ‖R.test n f r t ω‖ ≤ 1 :=
  ((R n).property).trial_bound (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl) f hr ht

theorem test_event (n : ℕ) (f : Resolve.Probe) (hr : (t:ℝ) < r)
    (ht : t < ((n+2:ℕ):ℝ≥0)) {s : ℝ≥0} (hst : s ≤ t)
    {A : Set (Base i)} (ha : MeasurableSet[past i s] A) :
    ∫ ω in A, R.test n f r t ω ∂law i = ∫ ω in A, R.test n f r s ω ∂law i :=
  ((R n).property).heat_event (admissible i hg) f hr ht hst ha

theorem order (n : ℕ) (ht : t < ((n+2:ℕ):ℝ≥0)) :
    ∀ᵐ ω ∂law i, ∀ᵐ z ∂slab t, slice (R.low n) ω z ≤ slice (R.top n) ω z := by
  filter_upwards [((R n).property).2.1] with ω h
  unfold slab
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  exact h z.1 hz.1 (hz.2.trans ht.le) z.2

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.rows_exist
#print axioms SHEUnified.L14Increment.Rows.test_meas
#print axioms SHEUnified.L14Increment.Rows.test_bound
#print axioms SHEUnified.L14Increment.Rows.test_event
#print axioms SHEUnified.L14Increment.Rows.order
