import Unified.RegularEndpointMoment
import Unified.RenewSize

/-! Quantitative dyadic chaining. The floor and approximation estimates
from RegularEndpointGrid are localized here to retain the actual modulus.
A fixed number of edges suffices to join the two rounded endpoints at
a common scale even when their distance exceeds one. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular.Chain
open Unified.Shift Unified.Shift.Endpoint

private def idx (x : ℝ) (n : ℕ) := ⌊x * 2^n⌋
private def approx (x : ℝ) (n : ℕ) := grid n (idx x n)

private lemma idx_mem {x : ℝ} {n : ℕ} (hx : |x| < n) : idx x n ∈ edges n := by
  rw [edges, Finset.mem_Ico,idx,Int.le_floor,Int.floor_lt]
  push_cast
  rw [← neg_mul]
  exact ⟨mul_le_mul_of_nonneg_right (abs_lt.mp hx).1.le (by positivity),
    mul_lt_mul_of_pos_right (abs_lt.mp hx).2 (by positivity)⟩

private lemma approx_lim (x : ℝ) : Tendsto (approx x) atTop (𝓝 x) := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hh := (tendsto_const_nhds (x:=x)).sub hl
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro n
    simp only [approx,grid,idx,div_pow,one_pow,sub_div' (by positivity : (2:ℝ)^n ≠ 0)]
    exact div_le_div_of_nonneg_right (Int.sub_one_lt_floor _).le (by positivity)
  · intro n
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (Int.floor_le _)

private lemma step {ρ : ℝ} {N n : ℕ} {x : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hf : Controlled ρ N f) (hn : N ≤ n) (hx : |x| < n) :
    dist (f (approx x n)) (f (approx x (n+1))) ≤ ρ ^ (n+1) := by
  have hi : 2 * idx x n ≤ idx x (n+1) := by
    rw [idx,idx,Int.le_floor,pow_succ]
    push_cast
    linarith [Int.floor_le (x * 2^n)]
  have hj : idx x (n+1) < 2 * idx x n + 2 := by
    rw [idx,idx,Int.floor_lt,pow_succ]
    push_cast
    linarith [Int.lt_floor_add_one (x * 2^n)]
  have he : approx x n = grid (n+1) (2 * idx x n) := by
    simp only [approx,grid,pow_succ,Int.cast_mul,Int.cast_ofNat]
    field_simp
  rw [he,show approx x (n+1) = grid (n+1) (idx x (n+1)) from rfl]
  rcases (show idx x (n+1) = 2 * idx x n ∨ idx x (n+1) = 2 * idx x n + 1 by omega) with h|h
  · rw [h,dist_self]; positivity
  rw [h,Real.dist_eq]
  apply hf _ (by omega)
  have hk := idx_mem hx
  rw [edges, Finset.mem_Ico] at hk ⊢
  push_cast
  rw [pow_succ]
  constructor <;> nlinarith [show 0 < (2:ℤ)^n by positivity]

private lemma approx_bound {ρ : ℝ} {N n : ℕ} {x : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hf : Controlled ρ N f) (hc : Continuous f)
    (hn : N ≤ n) (hx : |x| < n) :
    dist (f (approx x n)) (f x) ≤ ρ ^ (n+1) / (1-ρ) := by
  have hl : Tendsto (fun k => f (approx x (k+n))) atTop (𝓝 (f x)) :=
    (hc.tendsto _).comp ((approx_lim x).comp (tendsto_add_atTop_nat n))
  have hu (k : ℕ) : dist (f (approx x (k+n))) (f (approx x (k+1+n))) ≤ ρ^(n+1)*ρ^k := by
    rw [← pow_add,show n+1+k = k+n+1 by omega,show k+1+n = k+n+1 by omega]
    exact step hr hf (by omega) (hx.trans_le (Nat.cast_le.mpr (by omega)))
  simpa using dist_le_of_le_geometric_of_tendsto₀ ρ _ hr' hu hl

private lemma bridge {ρ : ℝ} {N m : ℕ} {x y : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hf : Controlled ρ N f) (hm : N ≤ m)
    (hx : |x| < m) (hy : |y| < m) (hxy : x ≤ y) :
    dist (f (approx x m)) (f (approx y m)) ≤ ((y-x)*2^m+1)*ρ^m := by
  have hi : idx x m ≤ idx y m := Int.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity))
  let L := (idx y m - idx x m).toNat
  have he : idx x m + (L:ℤ) = idx y m := by unfold L; omega
  let g (k : ℕ) := f (grid m (idx x m + k))
  have hg (k : ℕ) (hk : k ∈ Finset.range L) : dist (g k) (g (k+1)) ≤ ρ^m := by
    rw [Real.dist_eq]
    simp only [g,Nat.cast_add,Nat.cast_one,← add_assoc]
    apply hf m hm
    have h1 := idx_mem hx
    have h2 := idx_mem hy
    rw [edges, Finset.mem_Ico] at h1 h2 ⊢
    rw [Finset.mem_range] at hk
    omega
  have hu := (dist_le_range_sum_dist g L).trans (Finset.sum_le_sum hg)
  simp only [g, Nat.cast_zero,add_zero,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh : (idx x m : ℝ) + (L:ℝ) = (idx y m : ℝ) := by exact_mod_cast he
  unfold idx at hh
  linarith [Int.floor_le (y * 2^m),Int.lt_floor_add_one (x * 2^m)]

def width (n : ℕ) := (2*(n+1:ℝ))*2^(n+1)
def factor (n : ℕ) (ρ : ℝ) := (width n + 1 + 2*ρ/(1-ρ))/ρ

lemma factor_pos (n : ℕ) {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) : 0 < factor n ρ := by
  have : 0 < 1-ρ := by linarith
  unfold factor width
  positivity

private theorem ordered {n : ℕ} {x y ζ ρ : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hz : 0 < ζ) (he : (1/2:ℝ)^ζ = ρ)
    (hf : Controlled ρ (n+1) f) (hc : Continuous f)
    (hx : x ∈ Icc (-(n:ℝ)) n) (hy : y ∈ Icc (-(n:ℝ)) n) (hxy : x < y) :
    dist (f x) (f y) ≤ factor n ρ * dist x y ^ ζ := by
  have hd := sub_pos.mpr hxy
  have hw : 1 ≤ width n := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by norm_num))
  have hW : (2:ℝ)^(n+1) ≤ width n / (y-x) := by
    rw [le_div_iff₀ hd,width,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.1,hy.2]) (by positivity)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hW) (by norm_num : (1:ℝ) < 2)
  have hmn : n+1 ≤ m := by
    by_contra! hh
    exact hm'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show m+1 ≤ n+1 by omega)).trans hW)
  have hx' : |x| < m := lt_of_le_of_lt (abs_le.mpr hx) (Nat.cast_lt.mpr hmn)
  have hy' : |y| < m := lt_of_le_of_lt (abs_le.mpr hy) (Nat.cast_lt.mpr hmn)
  have hs : (y-x)*2^m ≤ width n := (le_div_iff₀' hd).mp hm
  have hu : dist (f x) (f y) ≤ (width n + 1 + 2*ρ/(1-ρ))*ρ^m := by
    have h1 := approx_bound hr hr' hf hc hmn hx'
    have h2 := approx_bound hr hr' hf hc hmn hy'
    have h3 := (bridge hr hf hmn hx' hy' hxy.le).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hs 1) (pow_nonneg hr.le _))
    rw [dist_comm] at h1
    refine (dist_triangle _ (f (approx y m)) _).trans ?_
    refine (add_le_add ((dist_triangle _ (f (approx x m)) _).trans
      (add_le_add h1 h3)) h2).trans_eq ?_
    rw [pow_succ]
    ring
  have hd' : (1/2:ℝ)^(m+1) ≤ dist x y := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_pos hd,div_pow,one_pow,div_le_iff₀ (by positivity)]
    exact hw.trans ((div_lt_iff₀' hd).mp hm').le
  have ha := Real.rpow_le_rpow (by positivity) hd' hz.le
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),he,pow_succ] at ha
  refine hu.trans ?_
  have hh := mul_le_mul_of_nonneg_left ha (factor_pos n hr hr').le
  convert hh using 1
  unfold factor
  field_simp

theorem modulus {n : ℕ} {x y ζ ρ : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hz : 0 < ζ) (he : (1/2:ℝ)^ζ = ρ)
    (hf : Controlled ρ (n+1) f) (hc : Continuous f)
    (hx : x ∈ Icc (-(n:ℝ)) n) (hy : y ∈ Icc (-(n:ℝ)) n) :
    dist (f x) (f y) ≤ factor n ρ * dist x y ^ ζ := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact ordered hr hr' hz he hf hc hx hy h
  · simp [Real.zero_rpow hz.ne']
  rw [dist_comm,dist_comm x]
  exact ordered hr hr' hz he hf hc hy hx h
end Unified.Regular.Chain
