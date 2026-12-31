import Unified.Laplace30.OrderDualDynkin
import ChainExponential
import Unified.Laplace30.G04CutoffB5R3
import OriginalDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14.Dual (Model)
open SHEUnified.R3
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder.Lattice
open Theory13.DC30 (ForwardLocal DualLocal Law Moment forwardSize comparison_first_moment)
variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {ξ γ : ℝ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Profile → ℝ → Ω → Profile}

/-- The V12 comparison and sign for every representing measure and
every positive cutoff, using the path compensation proof of the
dual increment in place of the local-exponential sufficient condition. -/
theorem compare_from_local_forward (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (ht : 0 < T) (hr : Represents L.κ ξ L.α γ)
    (hx : LocalForward P F L ξ γ T X) (f : Start D) :
    Comparison P L ξ γ T X f ∧
    ∀ (V W : Family L), Strong L V W → ∀ x ∈ cone D,
      (∫ η, Theory13.laplace D L.l x (V f (T,η)) ∂Q L) ≤ forward P D L.l T X f.val x := by
  have u := forward_increment ha' hξ hg hu hx
  have v := dual_dynamics hξ ha' hg hu hr T f
  refine ⟨comparison_of_dynamics ha' hξ hg hu ht hr u f v,?_⟩
  intro V W h x h0
  have rep : Theory13.DC30.Represents L.κ ξ γ L.α := fun r h0 =>
    ⟨(hr.identity r h0).1,(hr.identity r h0).2.symm⟩
  have cmp := (comparison_first_moment L.hl (NNReal.coe_pos.mpr ht) L.hα ha'
    hξ hg hu L.hε L.binary rep (u.law x h0) (dual_law h f T)
    (u.initial x h0) (dual_initial h f) (u.moment x h0) (dual_moment h f T)
    (u.dynkin x h0) (v V W h)).2
  simp only [laplace_ext_left,laplace_ext_right,dualPath,Real.toNNReal_coe] at cmp
  exact cmp

/-- The exact V8 defect on the original product P × Q, with the
L22 forward local input and no dual premise. -/
theorem defect_from_local_forward (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (ht : 0 < T) (hr : Represents L.κ ξ L.α γ)
    (hx : LocalForward P F L ξ γ T X) (f : Start D)
    (V W : Family L) (hV : Strong L V W) (x : Profile) (h0 : x ∈ cone D) :
    let R := ∫ t in (0:ℝ)..(T:ℝ), ∫ z, meshRemainder L ξ γ (X x t z.1)
      (dualPath L f V ((T:ℝ)-t) z.2) ∂P.prod (Q L)
    forward P D L.l T X f.val x - dualValue L T f V x = R ∧ 0 ≤ R :=
  arbitrary_cutoff_comparison_R2 hξ ha' hg hu ht hr
    (forward_increment ha' hξ hg hu hx) f V W hV x h0

end Unified.Laplace30.DualOrder.Lattice
