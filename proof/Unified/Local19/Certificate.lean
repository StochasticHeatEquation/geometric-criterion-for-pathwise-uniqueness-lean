import Unified.Local19.Cardinal
import Unified.Local19.Remainder

/-! Public interface for 25b7dffd, cert-chebyshev.tex.
The functional uses exact nodal values or supplied nodal data on each panel. -/

noncomputable section
open Polynomial Finset Real
open Set (Icc)

namespace Unified.Local19

structure Panel where
  lo : ℝ
  hi : ℝ
  n : ℕ
  lt : lo < hi
  pos : 0 < n

namespace Panel

variable (p : Panel)

def width : ℝ := p.hi - p.lo
def interval : Set ℝ := Icc p.lo p.hi
def point : Fin p.n → ℝ := node p.lo p.hi p.n
def fit (y : Fin p.n → ℝ) (x : ℝ) : ℝ := (interpolant p.lo p.hi y).eval x
def apply (f : ℝ → ℝ) : ℝ → ℝ := p.fit (f ∘ p.point)
def factor : ℝ := √(2 * (p.n : ℝ) - 1)
def cost : ℝ := 1 + (⌊p.factor⌋₊ : ℝ)

theorem point_mem (i : Fin p.n) : p.point i ∈ p.interval := node_mem p.lt i
theorem width_pos : 0 < p.width := sub_pos.mpr p.lt
theorem factor_nonneg : 0 ≤ p.factor := sqrt_nonneg _
theorem factor_le_cost : p.factor ≤ p.cost := by
  unfold cost
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem fit_node (y : Fin p.n → ℝ) (i : Fin p.n) : p.fit y (p.point i) = y i :=
  interpolant_node p.lt y i

theorem fit_exact (P : ℝ[X]) (hd : P.natDegree < p.n) (x : ℝ) :
    p.apply (fun t => P.eval t) x = P.eval x := by
  have he := interpolant_unique p.lt p.pos ((fun t => P.eval t) ∘ p.point) hd (fun _ => rfl)
  exact congrArg (fun q : ℝ[X] => q.eval x) he.symm

theorem fit_sum (y : Fin p.n → ℝ) (x : ℝ) :
    p.fit y x = ∑ i, row ((coordinate p.lo p.hi).eval x) i * y i :=
  interpolant_eval _ _ _ _

theorem fit_sub (y z : Fin p.n → ℝ) (x : ℝ) :
    p.fit y x - p.fit z x = p.fit (fun i => y i - z i) x := by
  simp only [fit_sum, mul_sub, sum_sub_distrib]

variable {B x b A E L : ℝ} {f : ℝ → ℝ}

theorem fit_bound (hB : 0 ≤ B) (y : Fin p.n → ℝ) (hy : ∀ i, |y i| ≤ B)
    (hx : x ∈ p.interval) : |p.fit y x| ≤ p.factor * B :=
  cert_chebyshev_norm p.lt p.pos hB y hy hx

theorem fit_error (hb : 0 < b) (hA : 0 ≤ A) (hf : DiscBound p.interval f b A)
    (hx : x ∈ p.interval) :
    |f x - p.apply f x| ≤ 2 * A * (p.width / (4 * b)) ^ p.n :=
  cert_chebyshev_error p.lt p.pos hb hA hf (interpolant_degree p.lt p.pos (f ∘ p.point))
    (interpolant_node p.lt (f ∘ p.point)) hx

/-- Both claims of cert-chebyshev, with no regularity required of the nodal
data for the operator norm. The second claim uses open discs. -/
theorem cert_chebyshev (hb : 0 < b) (hA : 0 ≤ A) (hf : DiscBound p.interval f b A) :
    (∀ B : ℝ, 0 ≤ B → ∀ y : Fin p.n → ℝ, (∀ i, |y i| ≤ B) →
      ∀ x ∈ p.interval, |p.fit y x| ≤ √(2 * (p.n : ℝ) - 1) * B) ∧
    (∀ x ∈ p.interval, |f x - p.apply f x| ≤ 2 * A * (p.width / (4 * b)) ^ p.n) :=
  ⟨fun _ hB y hy _ hx => p.fit_bound hB y hy hx, fun _ hx => p.fit_error hb hA hf hx⟩

theorem fit_perturb (hL : p.factor ≤ L) (hE : 0 ≤ E)
    (y z : Fin p.n → ℝ) (he : ∀ i, |y i - z i| ≤ E) (hx : x ∈ p.interval) :
    |p.fit y x - p.fit z x| ≤ L * E := by
  rw [p.fit_sub]
  exact (p.fit_bound hE _ he hx).trans (mul_le_mul_of_nonneg_right hL hE)

theorem fit_with_error (hb : 0 < b) (hA : 0 ≤ A) (hf : DiscBound p.interval f b A)
    (hL : p.factor ≤ L) (hE : 0 ≤ E) (y : Fin p.n → ℝ)
    (he : ∀ i, |f (p.point i) - y i| ≤ E) (hx : x ∈ p.interval) :
    |f x - p.fit y x| ≤ 2 * A * (p.width / (4 * b)) ^ p.n + L * E := by
  exact (abs_sub_le (f x) (p.apply f x) (p.fit y x)).trans
    (add_le_add (p.fit_error hb hA hf hx) (p.fit_perturb hL hE (f ∘ p.point) y he hx))

end Panel

end Unified.Local19
