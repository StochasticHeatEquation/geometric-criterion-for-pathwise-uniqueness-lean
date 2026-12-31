import Unified.Laplace30.OrderCompare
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

def LocalOnChain (L : Model D) (T : ℝ≥0) (f : Start D) : Prop :=
  ∀ V W : Family L, Strong L V W → ∀ u ∈ cone D,
    ∃ G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Space L)),
      Nonempty (DualLocal (Q L) G D L.l L.α L.ε L.κ L.e u T (dualPath L f V))

structure LocalForward (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (L : Model D) (ξ γ : ℝ) (T : ℝ≥0) (X : Profile → ℝ → Ω → Profile) : Prop where
  law : ∀ x ∈ cone D, Law P D T (X x)
  initial : ∀ x ∈ cone D, ∀ᵐ ω ∂P, X x 0 ω = Theory13.ext0 D x
  moment : ∀ x ∈ cone D, Moment P T (X x) (forwardSize D L.l ξ γ L.α)
  rate : ∀ x ∈ cone D, ∀ w ∈ cone D,
    Nonempty (ForwardLocal P F D L.l ξ γ L.α L.e w T (X x))

theorem chain_increment (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (hr : Represents L.κ ξ L.α γ) {f : Start D} (h : LocalOnChain L T f) :
    DualDynkin L T f := by
  intro V W hV u hn a b ha hab hb
  obtain ⟨G,⟨r⟩⟩ := h V W hV u hn
  have hα := (zero_lt_one.trans L.hα).le
  have rep : Theory13.DC30.Represents L.κ ξ γ L.α := fun r h0 =>
    ⟨(hr.identity r h0).1,(hr.identity r h0).2.symm⟩
  exact Theory13.DC30.dual_dynkin L.hl hα ha' hξ ((div_nonneg zero_le_one hα).trans hg)
    hu.le L.hε rep L.binary hn (dual_law hV f T) (dual_moment hV f T) r ha hab hb

theorem forward_increment (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (h : LocalForward P F L ξ γ T X) :
    Evolution P D L.l ξ γ L.α L.e T X := by
  refine ⟨h.law,h.initial,h.moment,?_⟩
  intro x hx w hw a b ha hab hb
  obtain ⟨r⟩ := h.rate x hx w hw
  have hα := (zero_lt_one.trans L.hα).le
  exact Theory13.DC30.forward_dynkin L.hl hα ha' hξ ((div_nonneg zero_le_one hα).trans hg)
    hu.le L.binary hw (h.law x hx) (h.moment x hx) r ha hab hb

theorem compare_from_exponentials (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (ht : 0 < T) (hr : Represents L.κ ξ L.α γ)
    (hx : LocalForward P F L ξ γ T X) (f : Start D) (hd : LocalOnChain L T f) :
    Comparison P L ξ γ T X f ∧
    ∀ (V W : Family L), Strong L V W → ∀ x ∈ cone D,
      (∫ η, Theory13.laplace D L.l x (V f (T,η)) ∂Q L) ≤ forward P D L.l T X f.val x := by
  have u := forward_increment ha' hξ hg hu hx
  have v := chain_increment ha' hξ hg hu hr hd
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

end Unified.Laplace30.DualOrder.Lattice
end
#check Unified.Laplace30.DualOrder.Lattice.chain_increment
#print axioms Unified.Laplace30.DualOrder.Lattice.chain_increment
#check Unified.Laplace30.DualOrder.Lattice.forward_increment
#print axioms Unified.Laplace30.DualOrder.Lattice.forward_increment
#check Unified.Laplace30.DualOrder.Lattice.compare_from_exponentials
#print axioms Unified.Laplace30.DualOrder.Lattice.compare_from_exponentials
