import Unified.RenewCompact
import Unified.MildSemigroup

/-! Dyadic control on expanding intervals. Only levels at or above a fixed
threshold are controlled. This gives equicontinuity on every compact interval. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift.Endpoint

def grid (n : ℕ) (k : ℤ) : ℝ := k / 2 ^ n

def edges (n : ℕ) : Finset ℤ :=
  Finset.Ico (-((n:ℤ)*2^n)) ((n:ℤ)*2^n)

def Controlled (ρ : ℝ) (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ n ≥ N, ∀ k ∈ edges n, |f (grid n k) - f (grid n (k+1))| ≤ ρ ^ n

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

private lemma close {ρ : ℝ} {N n : ℕ} {x y : ℝ} {f : ℝ → ℝ}
    (hr : 0 < ρ) (hf : Controlled ρ N f) (hn : N ≤ n) (hx : |x| < n)
    (hxy : x ≤ y) (hd : y - x < 1 / 2^n) :
    dist (f (approx x n)) (f (approx y n)) ≤ ρ ^ n := by
  have hi : idx x n ≤ idx y n := Int.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity))
  have hj : idx y n ≤ idx x n + 1 := by
    unfold idx
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hd]
  unfold approx
  rcases (show idx y n = idx x n ∨ idx y n = idx x n + 1 by omega) with h|h
  · rw [h,dist_self]; positivity
  rw [h,Real.dist_eq]
  exact hf n hn _ (idx_mem hx)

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

theorem equicontinuous {ρ : ℝ} {N : ℕ} (hr : 0 < ρ) (hr' : ρ < 1)
    {K : Set C(ℝ,ℝ≥0)} (hc : ∀ v ∈ K, Controlled ρ N (fun x => (v x : ℝ))) :
    Equicontinuous (fun v : K => (v.val : ℝ → ℝ≥0)) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
  have hh : Tendsto (fun n : ℕ => ρ^(n+1)/(1-ρ) + ρ^n + ρ^(n+1)/(1-ρ)) atTop (𝓝 0) := by
    have hd := (hl.comp (tendsto_add_atTop_nat 1)).div_const (1-ρ)
    simpa [Function.comp_def] using (hd.add hl).add hd
  obtain ⟨n,hn,hx,hb⟩ := ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|x|+1))).and
      (hh.eventually (gt_mem_nhds hε)))).exists
  refine ⟨min 1 (1 / 2^n),by positivity,?_⟩
  intro y hy v
  rw [Real.dist_eq,lt_min_iff] at hy
  have hxn : |x| < n := by linarith
  have hyn : |y| < n := by
    have h := abs_sub_abs_le_abs_sub y x
    linarith [hy.1]
  let f (z : ℝ) := (v.val z : ℝ)
  have hf : Continuous f := NNReal.continuous_coe.comp v.val.continuous
  have hv := hc v.val v.property
  have ha : dist (f (approx x n)) (f (approx y n)) ≤ ρ ^ n := by
    rcases le_total x y with h|h
    · exact close hr hv hn hxn h (abs_lt.mp hy.2).2
    rw [dist_comm]
    exact close hr hv hn hyn h (by linarith [(abs_lt.mp hy.2).1])
  rw [NNReal.dist_eq]
  change |f x - f y| < ε
  rw [← Real.dist_eq]
  refine lt_of_le_of_lt ?_ hb
  apply (dist_triangle (f x) (f (approx y n)) (f y)).trans
  apply add_le_add _ (approx_bound hr hr' hv hf hn hyn)
  apply (dist_triangle _ (f (approx x n)) _).trans
  rw [dist_comm (f x)]
  exact add_le_add (approx_bound hr hr' hv hf hn hxn) ha

end Unified.Shift.Endpoint
