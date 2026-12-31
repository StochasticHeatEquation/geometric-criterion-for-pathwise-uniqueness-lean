import RectangleFactor
open Real Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {h : ℝ}

def time (h : ℝ) (i : ℕ × ℕ) : ℝ≥0 := (5/4+2*h*i.1).toNNReal
def space (h : ℝ) (i : ℕ × ℕ) : ℝ := -1+2*√h*i.2
def startT (h : ℝ) (i : ℕ × ℕ) := time h i - h.toNNReal
def off (j i : ℕ × ℕ) : ℕ × ℕ × Bool :=
  (i.1-j.1,(i.2-j.2)+(j.2-i.2),decide (j.2 ≤ i.2))

lemma valT (hh : 0 < h) (i : ℕ × ℕ) : (time h i:ℝ) = 5/4+2*h*i.1 :=
  Real.coe_toNNReal _ (by positivity)
lemma lowT (hh : 0 < h) (i : ℕ × ℕ) : 1 ≤ (time h i:ℝ) := by
  rw [valT hh]; linarith [show 0 ≤ 2*h*i.1 by positivity]
lemma valS (hh : 0 < h) (hu : h ≤ 1) (i : ℕ × ℕ) :
    (startT h i:ℝ) = (time h i:ℝ) - h := by
  rw [startT,NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (hu.trans (lowT hh i))),
    Real.coe_toNNReal _ hh.le]

lemma ordT (hh : 0 < h) (hu : h ≤ 1) {i j : ℕ × ℕ} (ho : startT h j ≤ startT h i) :
    j.1 ≤ i.1 := by
  change (startT h j:ℝ) ≤ (startT h i:ℝ) at ho
  rw [valS hh hu,valS hh hu,valT hh,valT hh] at ho
  exact_mod_cast (le_of_mul_le_mul_left (by linarith : 2*h*j.1 ≤ 2*h*i.1) (by positivity))

theorem off_inj (hh : 0 < h) (hu : h ≤ 1) (S : Finset (ℕ × ℕ)) (j : ℕ × ℕ) :
    Set.InjOn (off j) ↑(S.filter fun i => startT h j ≤ startT h i) := by
  intro i hi k hk eq
  have a := ordT hh hu (mem_filter.mp hi).2
  have b := ordT hh hu (mem_filter.mp hk).2
  simp only [off,Prod.mk.injEq,decide_eq_decide] at eq
  ext <;> omega

theorem bounds (hh : 0 < h) (hu : h ≤ 1) {i j : ℕ × ℕ} (ho : startT h j ≤ startT h i) :
    let D := max (√h) (d (time h) (space h) i j)
    (((off j i).1:ℝ)+1)*(h/2) ≤ D^2 ∧
    (((off j i).2.1:ℝ)+1)*√h ≤ D ∧
    (((off j i).1:ℝ)+1)*(h/2) ≤ (time h i:ℝ) - startT h j := by
  let D := max (√h) (d (time h) (space h) i j)
  have hd : √h ≤ D := le_max_left .. 
  have hx : |space h i - space h j| ≤ D := (le_max_left ..).trans (le_max_right ..)
  have ht : √|(time h i:ℝ) - time h j| ≤ D := (le_max_right ..).trans (le_max_right ..)
  have a := ordT hh hu ho
  have ht' := (sqrt_le_iff.mp ht).2
  have hd' := (sqrt_le_iff.mp hd).2
  have ht'' := (le_abs_self _).trans ht'
  rw [valT hh,valT hh] at ht''
  dsimp only [off]
  rw [Nat.cast_sub a]
  refine ⟨by change _ ≤ D^2; linarith,?_,?_⟩
  · change _ ≤ D
    unfold space at hx
    have e := abs_le.mp hx
    rcases lt_trichotomy i.2 j.2 with hab|hab|hab
    · rw [Nat.sub_eq_zero_of_le hab.le,zero_add,Nat.cast_sub hab.le]
      have c : (i.2:ℝ)+1 ≤ j.2 := by exact_mod_cast hab
      nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg h)]
    · simpa [hab] using hd
    · rw [Nat.sub_eq_zero_of_le hab.le,add_zero,Nat.cast_sub hab.le]
      have c : (j.2:ℝ)+1 ≤ i.2 := by exact_mod_cast hab
      nlinarith [mul_le_mul_of_nonneg_left c (sqrt_nonneg h)]
  · rw [valS hh hu,valT hh,valT hh]
    have c : (j.1:ℝ) ≤ i.1 := by exact_mod_cast a
    nlinarith
#print axioms bounds
end RectangleScreen
