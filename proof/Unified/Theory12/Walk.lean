import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! Uniformization of the nearest-neighbour walk.  The rate is 1/l² and
each direction has probability 1/2.  The mask is applied at every visited
site, including both endpoints. -/

noncomputable section
open scoped Classical
open Real
namespace Unified.Theory12

def step (D : Set ℤ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ∈ D then (f (i+1) + f (i-1)) / 2 else 0

def walk (D : Set ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0, i, j => if i ∈ D then (if j = i then 1 else 0) else 0
  | n+1, i, j => step D (fun k => walk D n k j) i

def survival (D : Set ℤ) : ℕ → ℤ → ℝ
  | 0, i => if i ∈ D then 1 else 0
  | n+1, i => step D (survival D n) i

def clock (a : ℝ) (n : ℕ) : ℝ := exp (-a) * (a^n / n.factorial)

def prob (D : Set ℤ) (a : ℝ) (i j : ℤ) : ℝ :=
  ∑' n, clock a n * walk D n i j

def kernel (D : Set ℤ) (l t : ℝ) (i j : ℤ) : ℝ :=
  prob D (t/l^2) i j / l

theorem generator (D : Set ℤ) (l : ℝ) (f : ℤ → ℝ) {i : ℤ} (hi : i ∈ D) :
    (step D (D.indicator f) i - f i) / l^2 =
      (D.indicator f (i+1) + D.indicator f (i-1) - 2 * f i) / (2*l^2) := by
  rw [step, ite_eq_left hi]
  ring

theorem walk_nonneg (D : Set ℤ) (n : ℕ) (i j : ℤ) : 0 ≤ walk D n i j := by
  induction n generalizing i with
  | zero => simp only [walk]; split_ifs <;> norm_num
  | succ n ih =>
    rw [walk, step]
    split
    · exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
    · exact le_rfl

theorem walk_le_free (D : Set ℤ) (n : ℕ) (i j : ℤ) :
    walk D n i j ≤ walk Set.univ n i j := by
  induction n generalizing i with
  | zero => simp only [walk, Set.mem_univ, ite_true]; split_ifs <;> norm_num
  | succ n ih =>
    by_cases h : i ∈ D
    · simp only [walk, step, ite_eq_left h, Set.mem_univ, ite_true]
      exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
    · simpa only [walk, step, ite_eq_right h] using walk_nonneg Set.univ (n+1) i j

theorem walk_mass (D : Set ℤ) (n : ℕ) (i : ℤ) :
    HasSum (walk D n i) (survival D n i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i ∈ D
    · change HasSum (fun j => walk D 0 i j) _
      simp only [walk, survival, ite_eq_left h]
      exact hasSum_ite_eq i 1
    · simp [show walk D 0 i = fun _ => 0 by funext; simp [walk, h], survival, h]
  | succ n ih =>
    by_cases h : i ∈ D
    · change HasSum (fun j => walk D (n+1) i j) _
      simp only [walk, survival, step, ite_eq_left h]
      exact ((ih (i+1)).add (ih (i-1))).div_const 2
    · simp [show walk D (n+1) i = fun _ => 0 by funext; simp [walk, step, h],
        survival, step, h]

@[simp] theorem survival_free (n : ℕ) (i : ℤ) : survival Set.univ n i = 1 := by
  induction n generalizing i with
  | zero => simp [survival]
  | succ n ih => norm_num [survival, step, ih]

theorem clock_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ clock a n := by
  unfold clock
  positivity

theorem clock_geometric (a c : ℝ) :
    HasSum (fun n => clock a n * c^n) (exp (a*(c-1))) := by
  have h : HasSum (fun n : ℕ => (a*c)^n / n.factorial) (exp (a*c)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (a*c)).hasSum
  rw [show a*(c-1) = -a+a*c by ring, exp_add]
  refine (h.mul_left (exp (-a))).congr_fun ?_
  intro n
  simp only [clock, mul_pow]
  ring

theorem clock_mass (a : ℝ) : HasSum (clock a) 1 := by
  simpa using clock_geometric a 1

theorem free_joint {a : ℝ} (ha : 0 ≤ a) (i : ℤ) :
    Summable (fun p : ℕ × ℤ => clock a p.1 * walk Set.univ p.1 i p.2) := by
  refine (summable_prod_of_nonneg (fun p =>
    mul_nonneg (clock_nonneg ha p.1) (walk_nonneg _ _ _ _))).2 ⟨?_, ?_⟩
  · intro n
    exact ((walk_mass Set.univ n i).mul_left (clock a n)).summable
  · simp only [tsum_mul_left, (walk_mass Set.univ _ i).tsum_eq, survival_free, mul_one]
    exact (clock_mass a).summable

theorem joint {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i : ℤ) :
    Summable (fun p : ℕ × ℤ => clock a p.1 * walk D p.1 i p.2) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (clock_nonneg ha _) (walk_nonneg _ _ _ _))
    (fun _ => mul_le_mul_of_nonneg_left (walk_le_free _ _ _ _) (clock_nonneg ha _))
    (free_joint ha i)

theorem prob_mass {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i : ℤ) :
    HasSum (prob D a i) (∑' n, clock a n * survival D n i) := by
  have h := joint ha D i
  have hs : Summable (prob D a i) := h.prod_symm.prod
  rw [hs.hasSum_iff]
  change (∑' j, ∑' n, clock a n * walk D n i j) = _
  rw [Summable.tsum_comm (f := fun n j => clock a n * walk D n i j) h]
  simp only [tsum_mul_left, (walk_mass D _ i).tsum_eq]

theorem free_mass {a : ℝ} (ha : 0 ≤ a) (i : ℤ) : HasSum (prob Set.univ a i) 1 := by
  simpa [survival_free, (clock_mass a).tsum_eq] using prob_mass ha Set.univ i

theorem walk_cos (n : ℕ) (i : ℤ) (w b : ℝ) :
    HasSum (fun j => walk Set.univ n i j * cos (w*j+b))
      (cos (w*i+b) * cos w ^ n) := by
  induction n generalizing i with
  | zero =>
    simp only [walk, Set.mem_univ, ite_true, pow_zero, mul_one]
    refine (hasSum_ite_eq i (cos (w*i+b))).congr_fun ?_
    intro j
    by_cases hj : j = i <;> simp [hj]
  | succ n ih =>
    have h := ((ih (i+1)).add (ih (i-1))).div_const 2
    rw [show cos (w*i+b) * cos w ^ (n+1) =
      (cos (w*↑(i+1 : ℤ)+b)*cos w^n + cos (w*↑(i-1 : ℤ)+b)*cos w^n)/2 by
        push_cast
        rw [show w*((i:ℝ)+1)+b = w*i+b+w by ring,
          show w*((i:ℝ)-1)+b = w*i+b-w by ring, cos_add (w*i+b), cos_sub (w*i+b)]
        ring]
    refine h.congr_fun ?_
    intro j
    simp only [walk, step, Set.mem_univ, ite_true]
    ring


/-- A phase shift gives both real and imaginary parts of the transform. -/
theorem prob_cos {a : ℝ} (ha : 0 ≤ a) (i : ℤ) (w b : ℝ) :
    HasSum (fun j => prob Set.univ a i j * cos (w*j+b))
      (cos (w*i+b) * exp (a*(cos w-1))) := by
  let F := fun n j => clock a n * walk Set.univ n i j * cos (w*j+b)
  have h : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (free_joint ha i) ?_
    intro p
    change ‖clock a p.1 * walk Set.univ p.1 i p.2 * cos (w*p.2+b)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (clock_nonneg ha _) (walk_nonneg _ _ _ _))]
    exact mul_le_of_le_one_right (mul_nonneg (clock_nonneg ha _) (walk_nonneg _ _ _ _))
      (abs_cos_le_one _)
  have eq : (fun j => prob Set.univ a i j * cos (w*j+b)) = fun j => ∑' n, F n j := by
    funext j
    simp only [F, prob, tsum_mul_right]
  rw [eq, (show Summable (fun j => ∑' n, F n j) from h.prod_symm.prod).hasSum_iff,
    Summable.tsum_comm (f := F) h]
  refine Eq.trans ?_ ((clock_geometric a (cos w)).mul_left (cos (w*i+b))).tsum_eq
  refine tsum_congr fun n => ?_
  unfold F
  simp_rw [mul_assoc, tsum_mul_left, (walk_cos n i w b).tsum_eq]
  ring

def symbol (l r : ℝ) := (1 - cos (l*r)) / l^2

theorem multiplier {t : ℝ} (ht : 0 ≤ t) (l r : ℝ) (i j : ℤ) :
    HasSum (fun k => prob Set.univ (t/l^2) i k * cos (l*r*k - l*r*j))
      (cos (l*r*i - l*r*j) * exp (-t * symbol l r)) := by
  rw [show -t * symbol l r = t/l^2 * (cos (l*r)-1) by unfold symbol; ring]
  exact prob_cos (div_nonneg ht (sq_nonneg l)) i (l*r) (-(l*r*j))

theorem gaussian_control {t l r : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (hr : |l*r| ≤ π) :
    exp (-t * symbol l r) ≤ exp (-(2*t/π^2)*r^2) := by
  have h : 2/π^2*r^2 ≤ symbol l r := by
    rw [symbol, le_div_iff₀ (sq_pos_of_pos hl)]
    linarith [cos_le_one_sub_mul_cos_sq hr]
  apply exp_le_exp.mpr
  convert mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht) using 1
  ring

theorem symbol_error {l : ℝ} (hl : 0 < l) (r : ℝ) :
    |symbol l r - r^2/2| ≤ l^2*r^4/24 := by
  have lower : r^2/2 - l^2*r^4/24 ≤ symbol l r := by
    rw [symbol, le_div_iff₀ (sq_pos_of_pos hl)]
    linarith [cos_le_one_sub_sq_div_two_add_pow_four (l*r)]
  have upper : symbol l r ≤ r^2/2 := by
    rw [symbol, div_le_iff₀ (sq_pos_of_pos hl)]
    linarith [one_sub_sq_div_two_le_cos (x := l*r)]
  rw [abs_of_nonpos (sub_nonpos.mpr upper)]
  linarith

end Unified.Theory12
