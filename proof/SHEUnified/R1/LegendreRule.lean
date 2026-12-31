import SHEUnified.R1.LegendreNodes
import Unified.Theory04.Exact

noncomputable section
open Polynomial MeasureTheory
namespace SHEUnified.R1
open Unified.Local19

set_option maxRecDepth 4096
attribute [local irreducible] Rule19.discrete exactBasis

/-- Given any enumeration, compute the missing moments for that very
    enumeration. No permutation or choice of a second tuple is used. -/
def orderedRule (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (hi : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1) : Legendre19 :=
  ⟨t, hr, hi, ht, Unified.Theory04.exact37 ht hr hi⟩

theorem ordered_quadrature (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (hi : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ L : Legendre19, L.t = t ∧
      (∀ i, L.rule.w i = legendreWeight (t i)) ∧
      ∀ x ∈ Set.Icc (1/3 : ℝ) (1633/4000),
        ∀ β ∈ Set.Icc (0 : ℝ) (1/2), ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 20,
          |exactBasis x β v i - L.rule.discrete x β v i| < 1 / 10 ^ 15 := by
  let L := orderedRule t ht hr hi
  exact ⟨L, rfl, fun _ => rfl, fun x hx β hb v hv i =>
    L.cert_quadrature (x := x) (β := β) (v := v) hx hb hv i⟩

/-- Construct the rule in the very order supplied by positive_nodes. -/
theorem exact_rule :
    (∀ j : ℕ, (rodrigues j).eval 1 = 1) ∧
    ∃ L : Legendre19,
      Finset.univ.image L.t = (rodrigues 19).roots.toFinset ∧
      (rodrigues 19).roots.toFinset.card = 19 ∧
      (∀ x ∈ (rodrigues 19).roots.toFinset,
        x ∈ Set.Ioo (-1 : ℝ) 1 ∧ (derivative (rodrigues 19)).eval x ≠ 0 ∧
        19 * (rodrigues 18).eval x ≠ 0 ∧ 0 < legendreWeight x) ∧
      (∑ x ∈ (rodrigues 19).roots.toFinset, legendreWeight x) = 2 ∧
      (∀ P : ℝ[X], P.natDegree < 38 →
        (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) =
          ∑ x ∈ (rodrigues 19).roots.toFinset, legendreWeight x * P.eval x) ∧
      ∀ (a h : ℝ), 0 < h → ∀ P : ℝ[X], P.natDegree < 38 →
        (∫ s in Set.Ioc a (a + h), P.eval s) =
          ∑ i : Fin 19, h / 2 * legendreWeight (L.t i) *
            P.eval (a + h / 2 * (1 + L.t i)) := by
  obtain ⟨t, ht, hv⟩ := positive_nodes
  have hr : ∀ i, (rodrigues 19).eval (t i) = 0 := fun i => (hv i).1
  have hi : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1 := fun i => (hv i).2.1
  let L := orderedRule t ht hr hi
  have he : Finset.univ.image t = (rodrigues 19).roots.toFinset :=
    Unified.Theory04.all_roots ht hr
  refine ⟨Unified.Theory04.at_one, L, he, ?_, ?_, ?_, ?_, affine_rule L⟩
  · rw [← he, Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    rw [← he] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hv i).2
  · rw [← he, Finset.sum_image ht.injOn]
    exact L.mass
  · intro P hp
    rw [← he, Finset.sum_image ht.injOn]
    exact L.moments P hp

/-- A single rule works simultaneously at all admissible parameters. -/
theorem one_rule_quadrature :
    ∃ L : Legendre19, ∀ x ∈ Set.Icc (1/3 : ℝ) (1633/4000),
      ∀ β ∈ Set.Icc (0 : ℝ) (1/2), ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 20,
        |exactBasis x β v i - L.rule.discrete x β v i| < 1 / 10 ^ 15 := by
  obtain ⟨_, L, _⟩ := exact_rule
  exact ⟨L, fun x hx β hb v hv i =>
    L.cert_quadrature (x := x) (β := β) (v := v) hx hb hv i⟩

end SHEUnified.R1
end
