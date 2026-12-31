import ActualForward14
import ChainExponential

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (zeroOutside)
open Theory12.DC30 (activeSites marked_forward_actual marked_forward_on_sites)
open Unified.Laplace30.DualOrder.Lattice (Profile cone LocalForward)
open Theory14.Dual (Model)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {γ : ℝ}
    {B : Fixed δ.val} {a : Admissible δ.val γ} {Y : GridFamily Ω}

/-- Original uncut marked solution, simultaneously for all deterministic starts. -/
theorem marked_local_actual (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (T : ℝ≥0) : MarkedLocal N B a T := by
  intro k x hx Z hz w hw
  have hg := (div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power
  exact marked_forward_actual (Nat.succ_pos (k+1)) B.pos hg a.sub
    (fun i => hx i.val i.property) hz hw T

theorem marked_dynkin_grids (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (T : ℝ≥0) : MarkedDynkin N B a T :=
  (marked_local_actual N B a T).dynkin

theorem MarkedGrids.actual_evolution (h : MarkedGrids N B a Y) (T : ℝ≥0) :
    GridEvolution P B γ T Y :=
  h.evolution (marked_dynkin_grids N B a T)

theorem MarkedGrids.local_forward (h : MarkedGrids N B a Y) (k : ℕ) (T : ℝ≥0)
    (L : Model (domain k)) (hl : L.l = mesh k) (hd : L.α = δ.val)
    (he : ∀ i ∈ domain k, L.e i = activity B.A k i) :
    LocalForward P F L B.ξ γ T (Y k) := by
  have E := h.actual_evolution T k
  refine ⟨E.law,E.initial,?_,?_⟩
  · rw [hl,hd]
    exact E.moment
  · intro x hx w hw
    obtain ⟨Z,hz,eq⟩ := h k x hx
    rw [eq,hl,hd]
    have hg := (div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power
    exact marked_forward_on_sites (Nat.succ_pos (k+1)) B.pos hg a.sub
      (fun i => hx i.val i.property) hz hw (e := L.e)
      (fun i => (he i.val i.property).trans (jump_active B a k i).symm) T

/-- The same physical marked family works for every horizon, every matching
    dual model, every admissible cutoff and every permitted representing measure. -/
theorem marked_grids_actual (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) :
    ∃ Y, MarkedGrids N B a Y ∧ (∀ T : ℝ≥0, GridEvolution P B γ T Y) ∧
      ∀ (k : ℕ) (T : ℝ≥0) (L : Model (domain k)), L.l = mesh k → L.α = δ.val →
        (∀ i ∈ domain k, L.e i = activity B.A k i) → LocalForward P F L B.ξ γ T (Y k) := by
  obtain ⟨Y,h⟩ := marked_grids_exist N B a
  exact ⟨Y,h,h.actual_evolution,h.local_forward⟩

end Unified.Laplace30.DualOrder
end
#check Unified.Laplace30.DualOrder.marked_local_actual
#print axioms Unified.Laplace30.DualOrder.marked_local_actual
#check Unified.Laplace30.DualOrder.marked_dynkin_grids
#print axioms Unified.Laplace30.DualOrder.marked_dynkin_grids
#check Unified.Laplace30.DualOrder.MarkedGrids.actual_evolution
#print axioms Unified.Laplace30.DualOrder.MarkedGrids.actual_evolution
#check Unified.Laplace30.DualOrder.MarkedGrids.local_forward
#print axioms Unified.Laplace30.DualOrder.MarkedGrids.local_forward
#check Unified.Laplace30.DualOrder.marked_grids_actual
#print axioms Unified.Laplace30.DualOrder.marked_grids_actual
