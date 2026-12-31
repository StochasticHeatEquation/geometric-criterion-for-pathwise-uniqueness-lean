import Actual.SpatialMoment
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ}
    {K n : ℕ} {j : ℤ} {x z r q L H : ℝ}

def sampleAt (n : ℕ) (i : ℤ) : ℝ := (i:ℝ) / 2^n
def left (n : ℕ) (x : ℝ) := ⌊x * (2:ℝ)^n⌋
def indices (K n : ℕ) : Finset ℤ := Finset.Ico (-((K:ℤ)*2^n)) ((K:ℤ)*2^n)
def uniformStep (K n : ℕ) (r : ℝ) (f : ℝ → ℝ) :=
  ∀ j ∈ indices K n, dist (f (sampleAt n j)) (f (sampleAt n (j+1))) ≤ r^n

theorem sample_next (n : ℕ) (i : ℤ) :
    sampleAt n (i+1) = sampleAt n i + (1/2:ℝ)^n := by
  simp [sampleAt,add_div]

theorem left_bounds (x : ℝ) (n : ℕ) :
    sampleAt n (left n x) ≤ x ∧ x < sampleAt n (left n x) + (1/2:ℝ)^n := by
  rw [← sample_next,sampleAt,sampleAt,div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  push_cast
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem left_mem (hx : |x| < (K:ℝ)) (n : ℕ) : left n x ∈ indices K n := by
  rw [indices,Finset.mem_Ico,left,Int.le_floor,Int.floor_lt]
  push_cast
  rw [← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right (abs_lt.mp hx).1.le (by positivity),
    mul_lt_mul_of_pos_right (abs_lt.mp hx).2 (by positivity)⟩

theorem close_left (hle : x ≤ z) (hz : z - x < (1/2:ℝ)^n) :
    left n z = left n x ∨ left n z = left n x + 1 := by
  have h0 : left n x ≤ left n z := Int.floor_mono (mul_le_mul_of_nonneg_right hle (by positivity))
  have h1 : left n z < left n x + 2 := by
    rw [left,Int.floor_lt]
    push_cast
    rw [div_pow,one_pow,lt_div_iff₀ (by positivity)] at hz
    have h2 : x * 2 ^ n < (left n x:ℝ) + 1 := Int.lt_floor_add_one _
    linarith
  omega

theorem child (n : ℕ) (x : ℝ) :
    left (n+1) x = 2 * left n x ∨ left (n+1) x = 2 * left n x + 1 := by
  have h0 : 2 * left n x ≤ left (n+1) x := by
    rw [show left (n+1) x = ⌊x * (2:ℝ)^(n+1)⌋ from rfl,Int.le_floor,pow_succ]
    push_cast
    have : (left n x:ℝ) ≤ x * 2^n := Int.floor_le _
    linarith
  have h1 : left (n+1) x < 2 * left n x + 2 := by
    rw [show left (n+1) x = ⌊x * (2:ℝ)^(n+1)⌋ from rfl,Int.floor_lt,pow_succ]
    push_cast
    have : x * 2^n < (left n x:ℝ) + 1 := Int.lt_floor_add_one _
    linarith
  omega

def atLevel (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := f (sampleAt n (left n x))

theorem across {f : ℝ → ℝ} (h : uniformStep K n r f) (hx : |x| < (K:ℝ))
    (hz : |z| < (K:ℝ)) (hd : dist x z < (1/2:ℝ)^n) (hr : 0 ≤ r) :
    dist (atLevel f n x) (atLevel f n z) ≤ r^n := by
  rw [Real.dist_eq,abs_lt] at hd
  unfold atLevel
  rcases le_total x z with hl|hl
  · rcases close_left hl (n:=n) (by linarith) with he|he
    · rw [he,dist_self]; positivity
    rw [he]
    exact h _ (left_mem hx _)
  rw [dist_comm]
  rcases close_left hl (n:=n) (by linarith) with he|he
  · rw [he,dist_self]; positivity
  rw [he]
  exact h _ (left_mem hz _)

theorem finer {f : ℝ → ℝ} (h : uniformStep K (n+1) r f) (hx : |x| < (K:ℝ)) (hr : 0 ≤ r) :
    dist (atLevel f n x) (atLevel f (n+1) x) ≤ r^(n+1) := by
  have he : sampleAt n (left n x) = sampleAt (n+1) (2 * left n x) := by
    simp only [sampleAt,pow_succ,Int.cast_mul,Int.cast_ofNat]
    field_simp
  unfold atLevel
  rw [he]
  rcases child n x with hu|hu
  · rw [hu,dist_self]; positivity
  rw [hu]
  apply h
  have hi := left_mem hx n
  simp only [indices,Finset.mem_Ico,pow_succ,← mul_assoc] at hi ⊢
  omega

end SHEClosed.Actual.Regularity
