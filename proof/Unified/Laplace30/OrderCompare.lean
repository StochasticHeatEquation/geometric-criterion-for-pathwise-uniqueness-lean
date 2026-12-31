import Unified.Laplace30.OrderLaw

/-! L22's comparison_first_moment applied to the all-time killed
Poisson family. The two one-process increment formulas are explicit. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14.Dual (Model)
open SHEUnified.R3
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
open Theory13 (ext0 action exponent)
open Theory13.DC30 (Law Moment forwardSize comparison_first_moment)
variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {ξ γ l α : ℝ}

structure Evolution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Finset ℤ) (l ξ γ α : ℝ) (e : Profile)
    (T : ℝ≥0) (X : Profile → ℝ → Ω → Profile) : Prop where
  law : ∀ x ∈ cone D, Law P D T (X x)
  initial : ∀ x ∈ cone D, ∀ᵐ ω ∂P, X x 0 ω = ext0 D x
  moment : ∀ x ∈ cone D, Moment P T (X x) (forwardSize D l ξ γ α)
  dynkin : ∀ x ∈ cone D, ∀ w ∈ cone D, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    (∫ t in Ioc a b, ∫ ω, action D l α e (exponent ξ γ α) (X x t ω) w ∂P) =
      (∫ ω, Theory13.laplace D l (X x b ω) w ∂P) -
      ∫ ω, Theory13.laplace D l (X x a ω) w ∂P

def DualDynkin (L : Model D) (T : ℝ≥0) (f : Start D) : Prop :=
  ∀ (V W : Family L), Strong L V W → ∀ u ∈ cone D, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
    (∫ t in Ioc a b, ∫ η, action D L.l L.α L.e (Theory13.truncated L.κ L.ε)
      u (dualPath L f V t η) ∂Q L) =
      (∫ η, Theory13.laplace D L.l u (dualPath L f V b η) ∂Q L) -
      ∫ η, Theory13.laplace D L.l u (dualPath L f V a η) ∂Q L

theorem laplace_ext_left (D : Finset ℤ) (l : ℝ) (x f : Profile) :
    Theory13.laplace D l (ext0 D x) f = Theory13.laplace D l x f := by
  unfold Theory13.laplace
  congr 3
  exact Finset.sum_congr rfl fun i hi => by simp only [ext0,ite_eq_left hi]

theorem laplace_ext_right (D : Finset ℤ) (l : ℝ) (x f : Profile) :
    Theory13.laplace D l x (ext0 D f) = Theory13.laplace D l x f := by
  unfold Theory13.laplace
  congr 3
  exact Finset.sum_congr rfl fun i hi => by simp only [ext0,ite_eq_left hi]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Profile → ℝ → Ω → Profile}

theorem comparison_of_dynamics (ha' : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hu : γ < 1) (ht : 0 < T) (hr : Represents L.κ ξ L.α γ)
    (hx : Evolution P D L.l ξ γ L.α L.e T X)
    (f : Start D) (hd : DualDynkin L T f) :
    Comparison P L ξ γ T X f := by
  intro V W h x h0
  have rep : Theory13.DC30.Represents L.κ ξ γ L.α := fun r h0 =>
    ⟨(hr.identity r h0).1,(hr.identity r h0).2.symm⟩
  have eq := (comparison_first_moment L.hl (NNReal.coe_pos.mpr ht) L.hα ha'
    hξ hg hu L.hε L.binary rep (hx.law x h0) (dual_law h f T)
    (hx.initial x h0) (dual_initial h f) (hx.moment x h0) (dual_moment h f T)
    (hx.dynkin x h0) (hd V W h)).1
  simp only [laplace_ext_left,laplace_ext_right,dualPath,Real.toNNReal_coe] at eq
  exact eq

theorem lattice_dual_of_dynamics (hl : 0 < l) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hu : γ < 1) (ht : 0 < T)
    (e : Profile) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (f : Start D)
    (hx : Evolution P D l ξ γ α e T X)
    (hd : ∀ n : ℕ, DualDynkin (model (represents_kappa hξ ha ha' hg hu) hl ha e he n) T f) :
    Conditions D (forward P D l T X f.val) := by
  refine lattice_dual_proof hl hξ ha ha' hg hu ht e he f X
    (fun x h0 => (hx.law x h0).positive) ?_
  intro n
  exact comparison_of_dynamics ha' hξ hg hu ht (represents_kappa hξ ha ha' hg hu)
    hx f (hd n)

end Unified.Laplace30.DualOrder.Lattice
