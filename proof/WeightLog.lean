import Orders
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Theory03
noncomputable section
namespace CertDown
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

def downInt (m : ℝ) : ℤ := 2 * ⌊Z m * horner down (U m) 75 0 * 2^224⌋
def downGrid (m : ℝ) : Interval := ⟨downInt m,downInt m + 64⟩
theorem downGrid_mem {m : ℝ} (h : 1 ≤ m) (u : m ≤ 2) :
    inside (downGrid m) (Real.log m) := by
  have e := downward_log_enclosure h u
  unfold lower down eps at e
  unfold inside downGrid downInt down
  dsimp only
  push_cast
  constructor <;> linarith only [e.1,e.2]

def mnt (n : ℤ) := (n:ℝ)/S/(2:ℝ)^(Lanes.shift n)
def logAt (n : ℤ) := add (downGrid (mnt n)) (mul (point (Lanes.shift n)) (downGrid 2))
def logI (x : Interval) : Interval := ⟨(logAt x.lo).lo,(logAt x.hi).hi⟩

theorem logAt_mem {n : ℤ} (hn : 0 < n) :
    inside (logAt n) (Real.log ((n:ℝ)/S)) := by
  let k := Lanes.shift n
  let x := (n:ℝ)/S
  let m := x/(2:ℝ)^k
  have hnp : 0 < n.toNat := by omega
  have he : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hi : (2:ℝ)^n.toNat.log2 ≤ n := by
    rw [← he]
    exact_mod_cast Nat.log2_self_le hnp.ne'
  have hu : (n:ℝ) < (2:ℝ)^(n.toNat.log2+1) := by
    rw [← he]
    exact_mod_cast (Nat.lt_log2_self (n := n.toNat))
  have em : m = (n:ℝ)/2^n.toNat.log2 := by
    have hs : (S:ℝ) = 2^224 := by norm_num [S]
    unfold m x k Lanes.shift
    rw [hs,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,
      show (2:ℝ)^(224:ℤ) = (2:ℝ)^(224:ℕ) by norm_num]
    field_simp
  have h1 : 1 ≤ m := by rw [em,le_div_iff₀ (by positivity),one_mul]; exact hi
  have h2 : m ≤ 2 := by rw [em,div_le_iff₀ (by positivity),mul_comm,← pow_succ]; exact hu.le

  have ht := downGrid_mem (by norm_num : (1:ℝ) ≤ 2) le_rfl
  have eq : (n:ℝ)/S = m * (2:ℝ)^k := (div_mul_cancel₀ x (by positivity : (2:ℝ)^k ≠ 0)).symm
  rw [eq,Real.log_mul (by linarith) (by positivity), Real.log_zpow]
  exact add_mem (downGrid_mem h1 h2) (mul_mem (point_mem k) ht)

theorem logI_mem {a : Interval} {x : ℝ} (h : inside a x) (hp : 0 < a.lo) :
    inside (logI a) (Real.log x) := by
  have hl := (ends h).1
  have hu := (ends h).2
  have hz : 0 < (a.lo:ℝ)/S := div_pos (by exact_mod_cast hp) scale_pos
  rw [scaled]
  exact ⟨(scaled.mp (logAt_mem hp)).1.trans (mul_le_mul_of_nonneg_right
    (Real.log_le_log hz hl) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.log_le_log (hz.trans_le hl) hu) scale_pos.le).trans
    (scaled.mp (logAt_mem (hp.trans_le (ordered h)))).2⟩

#print axioms logI_mem
end CertDown
