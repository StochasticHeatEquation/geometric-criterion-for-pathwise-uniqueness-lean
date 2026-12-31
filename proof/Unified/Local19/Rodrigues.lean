import Unified.Local19.Normalize
import Unified.Local19.TransformTable

/-! Statement-side connection to degree-nineteen-legendre-weights,
cert-quadrature and cert-tests (25b7dffd). The normalized moment identity
and location of the roots are inputs from the separate Legendre component. -/

noncomputable section
open Finset Polynomial MeasureTheory

namespace Unified.Local19

def rodrigues (n : ℕ) : ℝ[X] :=
  C ((2 ^ n * (n.factorial : ℝ))⁻¹) * derivative^[n] ((X ^ 2 - 1) ^ n)

def legendreWeight (t : ℝ) : ℝ := 2 * (1 - t^2) / (19 * (rodrigues 18).eval t)^2

/-- The roots can be in any one fixed order, with each weight evaluated
at the very same root. The quadrature and the table use that one order. -/
structure Legendre19 where
  t : Fin 19 → ℝ
  root : ∀ i, (rodrigues 19).eval (t i) = 0
  interior : ∀ i, t i ∈ Set.Ioo (-1) 1
  distinct : Function.Injective t
  moments : ∀ P : ℝ[X], P.natDegree < 38 →
    (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) = ∑ i, legendreWeight (t i) * P.eval (t i)

namespace Legendre19

variable (L : Legendre19)

attribute [local irreducible] rodrigues legendreWeight

theorem positive (i : Fin 19) : 0 < legendreWeight (L.t i) := by
  let P := Lagrange.basis univ L.t i
  have hi : Set.InjOn L.t (↑(univ : Finset (Fin 19))) := L.distinct.injOn
  have hp : P.eval (L.t i) = 1 := Lagrange.eval_basis_self hi (mem_univ i)
  have hd : (P^2).natDegree < 38 := by
    unfold P
    rw [natDegree_pow, Lagrange.natDegree_basis hi (mem_univ i), card_univ, Fintype.card_fin]
    decide
  have eq := L.moments (P^2) hd
  simp only [eval_pow] at eq
  rw [sum_eq_single i, hp, one_pow, mul_one] at eq
  · rw [← eq, ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num)]
    exact intervalIntegral.integral_pos (by norm_num) (P.continuousOn.pow 2)
      (fun _ _ => sq_nonneg _) ⟨L.t i, Set.Ioo_subset_Icc_self (L.interior i),
        by rw [hp]; norm_num⟩
  · intro j _ hji
    have hj : P.eval (L.t j) = 0 := Lagrange.eval_basis_of_ne hji.symm (mem_univ j)
    rw [hj]
    ring
  · simp

theorem mass : ∑ i, legendreWeight (L.t i) = 2 := by
  have h := L.moments 1 (by simp)
  norm_num [Real.volume_real_Ioc_of_le (show (-1:ℝ) ≤ 1 by norm_num)] at h
  exact h.symm

def rule : Rule19 where
  t := L.t
  w := legendreWeight ∘ L.t
  inside i := Set.Ioo_subset_Icc_self (L.interior i)
  positive := L.positive
  mass := L.mass

theorem normalized : L.rule.Normalized := ⟨L.distinct, L.interior, L.moments⟩

attribute [local irreducible] Rule19.direct Rule19.discrete exactBasis

theorem cert_quadrature {x β v : ℝ} (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    |exactBasis x β v i - L.rule.discrete x β v i| < 1 / 10 ^ 15 :=
  L.normalized.polynomial.quadrature hx hβ hv i

def table {T : TestedTable} (a : L.rule.Assembly amplitudeNode T) : SharedTable :=
  Rule19.Assembly.fromGauss L.rule a L.normalized.gauss

theorem table_entry {T : TestedTable} (a : L.rule.Assembly amplitudeNode T)
    (r k j l i) : (L.table a).entries r k j l i =
      (T.z r k i j l + 2 ^ 397) / 2 ^ 398 + T.block.sign r (serial r k i j l) := rfl

end Legendre19
end Unified.Local19
