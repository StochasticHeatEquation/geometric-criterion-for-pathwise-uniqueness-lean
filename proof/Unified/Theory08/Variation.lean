import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

/-- The same right derivative is used in the full linear Lévy subtraction
and in the Gaussian second derivative. -/
def rightD (u : ℝ → ℝ) := derivWithin u (Ici 0)
def compError (u : ℝ → ℝ) (x : ℝ) := u x - u 0 - x * rightD u 0

def factor (a b e x : ℝ) := a + b*x + e*(x^2/(1+x))
def slope (b e x : ℝ) := b + e*((2*x*(1+x)-x^2)/(1+x)^2)

theorem factor_deriv (a b e x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (factor a b e) (slope b e x) x := by
  have h := hasDerivAt_id' x
  have q := (h.pow 2).fun_div (h.const_add 1) (by dsimp; positivity)
  unfold factor slope
  convert ((h.const_mul b).const_add a).add (q.const_mul e) using 1
  norm_num

theorem slope_deriv (b e : ℝ) : HasDerivAt (slope b e) (2*e) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have d := h.const_add 1
  have q := (((h.const_mul 2).mul d).sub (h.pow 2)).fun_div (d.pow 2) (by norm_num)
  unfold slope
  convert (q.const_mul e).const_add b using 1
  norm_num
  ring

variable {u B : ℝ → ℝ} {a b e z : ℝ}

/-- Equality only for nonnegative marks suffices, even for the second derivative. -/
def Profile (u B : ℝ → ℝ) (z a b e : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → u x = B (z*(1+x)) * factor a b e x

def delta (B : ℝ → ℝ) (z : ℝ) := z * deriv B z
def delta2 (B : ℝ → ℝ) (z : ℝ) := delta B z + z^2 * deriv (deriv B) z

theorem delta_twice
    (hdd : DifferentiableAt ℝ (deriv B) z) : delta (delta B) z = delta2 B z := by
  have d : HasDerivAt (delta B) (1 * deriv B z + z * deriv (deriv B) z) z :=
    (hasDerivAt_id' z).mul hdd.hasDerivAt
  rw [delta, d.deriv, delta2, delta]
  ring

theorem Profile.derivAt (h : Profile u B z a b e) {x : ℝ} (hx : 0 ≤ x)
    (hd : DifferentiableAt ℝ B (z*(1+x))) :
    rightD u x = deriv B (z*(1+x)) * z * factor a b e x + B (z*(1+x)) * slope b e x := by
  have dh := hd.hasDerivAt.comp x (((hasDerivAt_id' x).const_add 1).const_mul z)
  have du := (dh.mul (factor_deriv a b e x hx)).hasDerivWithinAt (s := Ici 0)
  have dv := du.congr_of_mem (f₁ := u) (fun y hy => h y hy) hx
  simpa [rightD, Function.comp_def] using dv.derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem Profile.first (h : Profile u B z a b e) (hd : DifferentiableAt ℝ B z) :
    rightD u 0 = a * delta B z + b * B z := by
  rw [h.derivAt le_rfl (by simpa using hd)]
  simp [slope, factor, delta]
  ring

/-- Exact compensated remainder. The last summand accounts for both
single insertions and the diagonal contribution of the two-point kernel. -/
theorem Profile.remainder (h : Profile u B z a b e) (hd : DifferentiableAt ℝ B z)
    {x : ℝ} (hx : 0 ≤ x) :
    compError u x =
      a*(B (z*(1+x)) - B z - x*delta B z) +
      b*x*(B (z*(1+x)) - B z) + e*x^2/(1+x)*B (z*(1+x)) := by
  rw [compError, h x hx, h 0 le_rfl, h.first hd]
  simp only [factor, add_zero, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
  ring

def tangent (B : ℝ → ℝ) (z a b e x : ℝ) :=
  deriv B (z*(1+x)) * z * factor a b e x + B (z*(1+x)) * slope b e x

private theorem shifted (D : ℝ → ℝ) (hd : DifferentiableAt ℝ D z) :
    HasDerivAt (fun x : ℝ => D (z*(1+x))) (deriv D z * z) 0 := by
  have dh : HasDerivAt (fun x : ℝ => z*(1+x)) z 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul z
  exact hd.hasDerivAt.comp_of_eq 0 dh (by simp)

private theorem tangent_deriv (hd : DifferentiableAt ℝ B z)
    (hdd : DifferentiableAt ℝ (deriv B) z) :
    HasDerivAt (tangent B z a b e)
      (a*(delta2 B z - delta B z) + 2*b*delta B z + 2*e*B z) 0 := by
  have h1 := ((shifted _ hdd).mul_const z).mul (factor_deriv a b e 0 le_rfl)
  have h2 := (shifted _ hd).mul (slope_deriv b e)
  convert h1.add h2 using 1
  all_goals first | rfl | (simp [factor, slope, delta2, delta]; ring)

theorem Profile.second (h : Profile u B z a b e)
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ B y) (hdd : DifferentiableAt ℝ (deriv B) z) :
    rightD (rightD u) 0 =
      a*(delta2 B z - delta B z) + 2*b*delta B z + 2*e*B z := by
  have ht : Tendsto (fun x : ℝ => z*(1+x)) (𝓝[≥] 0) (𝓝 z) := by
    have hc : Continuous (fun x : ℝ => z*(1+x)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ici 0)).tendsto
  have he : rightD u =ᶠ[𝓝[≥] 0] tangent B z a b e := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually hd] with x hx dx
    exact h.derivAt hx dx
  have du := tangent_deriv (a := a) (b := b) (e := e) hd.self_of_nhds hdd
  exact (du.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he self_mem_Ici).derivWithin
    (uniqueDiffOn_Ici 0 0 self_mem_Ici)

end Unified.Theory08
