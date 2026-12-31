import V19RealFloor

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory07.Grid.Fixed (scaled scale_pos ends ordered)

theorem mantissa_lo (n : ℤ) :
    (Trans.mantissa n).lo = ⌊CertDown.mnt n * 2^224⌋ := by
  let k := Trans.exponent n
  have a : CertDown.mnt n * 2^224 = (n:ℝ)/(2:ℝ)^k := by
    have hs : (Fixed.S:ℝ) = (2:ℝ)^224 := by norm_num [Fixed.S]
    change (n:ℝ) / Fixed.S / (2:ℝ)^k * 2^224 = _
    rw [hs]
    field_simp
  rw [a]
  change (if 0 ≤ k then Fixed.divInt ⟨n,n⟩ (2^k.toNat)
    else (⟨n*2^(-k).toNat,n*2^(-k).toNat⟩ : I)).lo = _
  by_cases h : 0 ≤ k
  · rw [ite_eq_left h]
    have e : (2:ℝ)^k = ((2^k.toNat : ℤ) : ℝ) := by
      push_cast
      rw [← zpow_natCast,Int.toNat_of_nonneg h]
    rw [e,floor_q _ _ (by positivity)]
    rfl
  · rw [ite_eq_right h]
    have e : (2:ℝ)^k = (((2^(-k).toNat : ℤ) : ℝ))⁻¹ := by
      push_cast
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -k),zpow_neg,inv_inv]
    rw [e,div_inv_eq_mul,← Int.cast_mul,Int.floor_intCast]

theorem mantissa_bounds {n : ℤ} (hn : 0 < n) :
    1 ≤ CertDown.mnt n ∧ CertDown.mnt n ≤ 2 := by
  let m := CertDown.mnt n
  have hnp : 0 < n.toNat := by omega
  have he : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hi : (2:ℝ)^n.toNat.log2 ≤ n := by
    rw [← he]
    exact_mod_cast Nat.log2_self_le hnp.ne'
  have hu : (n:ℝ) < (2:ℝ)^(n.toNat.log2+1) := by
    rw [← he]
    exact_mod_cast (Nat.lt_log2_self (n:=n.toNat))
  have em : m = (n:ℝ)/2^n.toNat.log2 := by
    have hs : (Unified.Theory07.Grid.Fixed.S:ℝ) = 2^224 := by norm_num [Unified.Theory07.Grid.Fixed.S]
    unfold m CertDown.mnt Unified.Theory07.Grid.Lanes.shift
    rw [hs,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,
      show (2:ℝ)^(224:ℤ) = (2:ℝ)^(224:ℕ) by norm_num]
    field_simp
  change 1 ≤ m ∧ m ≤ 2
  rw [em,le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity),mul_comm,←pow_succ]
  exact ⟨hi,hu.le⟩

theorem fast_log_sound {n : ℤ} (hn : 0 < n) :
    Holds (fastLog Trans.lnTwo n) (Real.log ((n:ℝ) / Fixed.S)) := by
  let m := CertDown.mnt n
  let k := Trans.exponent n
  obtain ⟨l,u⟩ := mantissa_bounds hn
  let a := (Trans.mantissa n).lo
  let z := oldZ a
  let v := 2*(z*logSeries (z*z/Fixed.S) 75/Fixed.S)
  have e : CertDown.downInt m = v := by
    have g := down_integer l
    dsimp only at g
    rw [←mantissa_lo] at g
    exact g
  have r : Holds ⟨v,v+64⟩ (Real.log m) := by
    have w := CertDown.downGrid_mem l u
    unfold CertDown.downGrid at w
    rw [e] at w
    exact w
  have t := r.add ((Holds.point k).mul old_log_two)
  have eq : (n:ℝ)/Fixed.S = m*(2:ℝ)^k := (div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)).symm
  rw [eq,Real.log_mul (by exact ne_of_gt (lt_of_lt_of_le zero_lt_one l)) (by positivity),
    Real.log_zpow]
  exact t

theorem log_range {a : I} {x : ℝ} (h : Holds a x) (hp : 0<a.lo) :
    Holds (logRange Trans.lnTwo a) (Real.log x) := by
  have hl := (ends h).1
  have hu := (ends h).2
  have hz : 0 < (a.lo:ℝ)/Fixed.S := div_pos (by exact_mod_cast hp) scale_pos
  have hhi : a.lo ≤ a.hi := ordered h
  exact scaled.mpr ⟨(scaled.mp (fast_log_sound hp)).1.trans (mul_le_mul_of_nonneg_right
    (Real.log_le_log hz hl) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.log_le_log (hz.trans_le hl) hu) scale_pos.le).trans
    (scaled.mp (fast_log_sound (hp.trans_le hhi))).2⟩
#print axioms log_range
end V19Receipt
