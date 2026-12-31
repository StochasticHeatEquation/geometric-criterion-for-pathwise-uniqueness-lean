import Unified.Local19.HermiteIntegral
import Unified.Local19.Gauss

/-! Polynomial inputs for the 19-node Legendre rule. These conditions
are independent of the kernel, shift and certificate table. -/

noncomputable section
open Finset Polynomial MeasureTheory

namespace Unified.Local19.Rule19

variable (g : Rule19)

structure PolynomialRule : Prop where
  distinct : Function.Injective g.t
  interior : ∀ i, g.t i ∈ Set.Ioo (-1) 1
  moments : ∀ a h : ℝ, 0 < h → ∀ P : ℝ[X], P.natDegree < 38 →
    (∫ s in Set.Ioc a (a+h), P.eval s) = g.panel a h (fun s => P.eval s)
  square : ∀ a h : ℝ, 0 < h → nodalMass (g.nodeAt a h) a h ≤ 2*h*(h/4)^38

variable {g}

theorem PolynomialRule.gauss (G : g.PolynomialRule) : g.GaussBound := by
  intro f a h b A hh hb hA hd
  have hu : Function.Injective (g.nodeAt a h) := by
    intro i j hei
    unfold nodeAt at hei
    exact G.distinct (add_left_cancel (mul_left_cancel₀ (by positivity : h / 2 ≠ 0)
      (add_left_cancel hei)))
  have hi (i) : g.nodeAt a h i ∈ Set.Ioo a (a+h) := by
    obtain ⟨hl, hr⟩ := G.interior i
    unfold nodeAt
    constructor <;> nlinarith
  exact hermite_gauss (w := g.weightAt h) hu hi (G.moments a h hh) (G.square a h hh) hb hA hd

attribute [local irreducible] direct discrete exactBasis

theorem PolynomialRule.quadrature (G : g.PolynomialRule) {x β v : ℝ}
    (hx : x ∈ Set.Icc (1/3) (1633/4000)) (hβ : β ∈ Set.Icc 0 (1/2))
    (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    |exactBasis x β v i - g.discrete x β v i| < 1 / 10 ^ 15 :=
  g.full_error hx hβ hv i G.gauss

end Unified.Local19.Rule19
