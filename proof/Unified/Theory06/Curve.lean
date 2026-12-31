import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous Bernstein evaluation for the residual test, in integer grid units. -/
noncomputable section
namespace Unified.Theory06

def UnitPt (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

def mix (t a b : ℝ) := (1-t)*a+t*b

theorem mix_le {t a b c d : ℝ} (ht : UnitPt t) (ha : a ≤ c) (hb : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem mix_lt {t a b c : ℝ} (ht : UnitPt t) (ha : a < c) (hb : b < c) :
    mix t a b < c := by
  have h := mix_le ht (le_max_left a b) (le_max_right a b)
  have e : mix t (max a b) (max a b) = max a b := by unfold mix; ring
  exact lt_of_le_of_lt (h.trans_eq e) (max_lt ha hb)

/-- de Casteljau evaluation, using exactly the controls numbered 0 through n. -/
def curve : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, a => a 0
  | n+1, t, a => mix t (curve n t a) (curve n t (fun i => a (i+1)))

variable {n : ℕ} {t : ℝ}

theorem mono (ht : UnitPt t) {a b : ℕ → ℝ} (h : ∀ i ≤ n, a i ≤ b i) :
    curve n t a ≤ curve n t b := by
  induction n generalizing a b with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    simp only [curve]
    exact mix_le ht (ih fun i hi => h i (by omega)) (ih fun i hi => h (i+1) (by omega))

theorem curve_lt (ht : UnitPt t) {a : ℕ → ℝ} {c : ℝ} (h : ∀ i ≤ n, a i < c) :
    curve n t a < c := by
  induction n generalizing a with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [curve]
    exact mix_lt ht (ih fun i hi => h i (by omega)) (ih fun i hi => h (i+1) (by omega))

theorem affine (n : ℕ) (t a b : ℝ) :
    curve n t (fun i => a + i*b) = a + (n:ℝ)*t*b := by
  induction n generalizing a with
  | zero => simp [curve]
  | succ n ih =>
    have e : (fun i : ℕ => a + (↑(i+1) : ℝ)*b) = fun i : ℕ => (a+b) + i*b := by
      funext i
      push_cast
      ring
    rw [curve, e, ih, ih]
    unfold mix
    push_cast
    ring

theorem constant (n : ℕ) (t c : ℝ) : curve n t (fun _ => c) = c := by
  simpa using affine n t c 0

theorem linear (n : ℕ) (t u v : ℝ) (a b : ℕ → ℝ) :
    curve n t (fun i => u*a i + v*b i) = u*curve n t a + v*curve n t b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [curve, ih, ih (fun i => a (i+1)) (fun i => b (i+1)), curve, curve]
    unfold mix
    ring

/-- The integer control inequality is the output of Literal.chord_bound. -/
theorem chord {a : ℕ → ℝ} {l r : ℝ} (hn : 0 < n) (ht : UnitPt t)
    (h : ∀ i ≤ n, (n:ℝ)*a i ≤ ((n:ℝ)-i)*l + i*r) :
    curve n t a ≤ mix t l r := by
  have e := mono (n := n) (a := fun i => (n:ℝ)*a i)
    (b := fun i => (n:ℝ)*l + i*(r-l)) ht (fun i hi => by
      calc
        _ ≤ _ := h i hi
        _ = _ := by ring)
  have sc : curve n t (fun i => (n:ℝ)*a i) = (n:ℝ)*curve n t a := by
    simpa using linear n t n 0 a a
  rw [sc, affine] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  exact e.trans_eq (by unfold mix; ring)

theorem chord21 (a : ℕ → ℤ) (l r : ℤ) (ht : UnitPt t)
    (h : ∀ i : ℕ, i ≤ 21 → 21*a i ≤ (21-(i:ℤ))*l + i*r) :
    curve 21 t (fun i => (a i : ℝ)) ≤ mix t l r := by
  apply chord (by decide) ht
  intro i hi
  exact_mod_cast h i hi

/-- The original control test only gives one rectangular inequality, not two
independent chord hypotheses. -/
theorem rectangle {m : ℕ} {x y : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hx : UnitPt x) (hy : UnitPt y) (a : ℕ → ℕ → ℝ) (p q r s : ℝ)
    (h : ∀ i ≤ n, ∀ j ≤ m, (n:ℝ)*m*a i j ≤
      ((n:ℝ)-i)*(((m:ℝ)-j)*p+j*q)+i*(((m:ℝ)-j)*r+j*s)) :
    curve n x (fun i => curve m y (a i)) ≤ mix x (mix y p q) (mix y r s) := by
  apply chord hn hx
  intro i hi
  have sc : (n:ℝ)*curve m y (a i) = curve m y (fun j => (n:ℝ)*a i j) := by
    simpa using (linear m y n 0 (a i) (a i)).symm
  rw [sc]
  have e := chord (a := fun j => (n:ℝ)*a i j) (l := ((n:ℝ)-i)*p+i*r)
    (r := ((n:ℝ)-i)*q+i*s) hm hy (fun j hj => by
      calc
        _ = (n:ℝ)*m*a i j := by ring
        _ ≤ _ := h i hi j hj
        _ = _ := by ring)
  exact e.trans_eq (by unfold mix; ring)

#print axioms chord21
#print axioms rectangle
end Unified.Theory06
