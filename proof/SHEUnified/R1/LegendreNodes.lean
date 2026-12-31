import Unified.Theory04.Roots
import Unified.Local19.Rodrigues

noncomputable section
open Polynomial MeasureTheory
namespace SHEUnified.R1
open Unified.Local19

/-- The denominator is nonzero at every interior root, before any
    quadrature rule, moment identity or ordering has been chosen. -/
theorem root_weight {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hr : (rodrigues 19).eval x = 0) :
    (derivative (rodrigues 19)).eval x ≠ 0 ∧
    19 * (rodrigues 18).eval x ≠ 0 ∧ 0 < legendreWeight x := by
  have hd := Unified.Theory04.simple 19 x hx hr
  have hp : 0 < 1 - x ^ 2 := by
    have hp₁ : 0 < x + 1 := by linarith [hx.1]
    have hp₂ : 0 < 1 - x := by linarith [hx.2]
    nlinarith [mul_pos hp₁ hp₂]
  have h := Unified.Theory04.lowering_eval (j := 19) (by decide) x
  change (1 - x ^ 2) * (derivative (rodrigues 19)).eval x +
    ((19 : ℕ) : ℝ) * x * (rodrigues 19).eval x =
    ((19 : ℕ) : ℝ) * (rodrigues 18).eval x at h
  norm_num [hr] at h
  have hn : 19 * (rodrigues 18).eval x ≠ 0 := by
    rw [← h]
    exact mul_ne_zero hp.ne' hd
  exact ⟨hd, hn, div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hp) (sq_pos_of_ne_zero hn)⟩

/-- In the Local19 convention, the very same tuple supplies the 19
    distinct interior roots, nonzero denominators and positive weights. -/
theorem positive_nodes :
    ∃ t : Fin 19 → ℝ, Function.Injective t ∧ ∀ i,
      (rodrigues 19).eval (t i) = 0 ∧ t i ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (derivative (rodrigues 19)).eval (t i) ≠ 0 ∧
      19 * (rodrigues 18).eval (t i) ≠ 0 ∧ 0 < legendreWeight (t i) := by
  obtain ⟨t, ht, h⟩ := Unified.Theory04.nodes 19
  exact ⟨t, ht, fun i => ⟨(h i).1, (h i).2, root_weight (h i).2 (h i).1⟩⟩

/-- Preserve the input order when rescaling the nodes and weights.
    This applies to an already constructed rule. -/
theorem affine_rule (L : Legendre19) (a h : ℝ) (hh : 0 < h)
    (P : ℝ[X]) (hp : P.natDegree < 38) :
    (∫ s in Set.Ioc a (a + h), P.eval s) =
      ∑ i : Fin 19, h / 2 * legendreWeight (L.t i) *
        P.eval (a + h / 2 * (1 + L.t i)) :=
  L.normalized.affine a h hh P hp

end SHEUnified.R1
end
