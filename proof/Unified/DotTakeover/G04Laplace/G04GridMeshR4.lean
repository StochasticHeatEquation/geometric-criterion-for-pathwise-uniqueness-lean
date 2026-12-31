import Unified.DotTakeover.G04Laplace.G04GridFiniteR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 600000
namespace G04.Dual.Grid

def mesh (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := T*(i:ℝ≥0)/(n+1)

theorem mesh_mono (T : ℝ≥0) (n : ℕ) : Monotone (mesh T n) := by
  intro i j hij
  unfold mesh
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) zero_le) zero_le

@[simp] theorem mesh_zero (T : ℝ≥0) (n : ℕ) : mesh T n 0 = 0 := by simp [mesh]

@[simp] theorem mesh_end (T : ℝ≥0) (n : ℕ) : mesh T n (n+1) = T := by
  unfold mesh
  norm_cast
  exact mul_div_cancel_right₀ _ (by positivity)

theorem mesh_step (T : ℝ≥0) (n i : ℕ) :
    ((mesh T n (i+1):ℝ≥0):ℝ) - ((mesh T n i:ℝ≥0):ℝ) = (T:ℝ)/(n+1) := by
  simp only [mesh,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one]
  ring

def meshIndex (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℕ :=
  ⌈(s:ℝ)*(n+1)/(T:ℝ)⌉₊ - 1

theorem meshIndex_cell {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (n : ℕ) :
    meshIndex T n s < n+1 ∧ mesh T n (meshIndex T n s) < s ∧ s ≤ mesh T n (meshIndex T n s+1) := by
  let x := (s:ℝ)*(n+1)/(T:ℝ)
  let k := ⌈x⌉₊
  have hx : 0 < x := by
    unfold x
    exact div_pos (mul_pos (NNReal.coe_pos.mpr hs.1) (by positivity)) (NNReal.coe_pos.mpr hT)
  have hk : 0 < k := by
    by_contra! h0
    have h := Nat.le_ceil x
    have he : k = 0 := Nat.eq_zero_of_le_zero h0
    change x ≤ (k:ℝ) at h
    rw [he,Nat.cast_zero] at h
    exact hx.not_ge h
  have hi : meshIndex T n s + 1 = k := Nat.sub_add_cancel hk
  have hkn : k ≤ n+1 := by
    apply Nat.ceil_le.mpr
    change x ≤ ((n+1:ℕ):ℝ)
    unfold x
    rw [div_le_iff₀ (show 0 < (T:ℝ) from hT)]
    push_cast
    exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs.2) (by positivity)).trans_eq (mul_comm _ _)
  have hceil : x ≤ (k:ℝ) := Nat.le_ceil x
  have hceil' : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hi' : (meshIndex T n s:ℝ)+1 = (k:ℝ) := by exact_mod_cast hi
  refine ⟨by omega,?_,?_⟩
  · rw [← NNReal.coe_lt_coe]
    simp only [mesh,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one]
    rw [div_lt_iff₀ (by positivity)]
    have h : (meshIndex T n s:ℝ) < x := by linarith
    have := (lt_div_iff₀ (show 0 < (T:ℝ) from hT)).mp h
    linarith
  · rw [hi,← NNReal.coe_le_coe]
    simp only [mesh,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one]
    rw [le_div_iff₀ (by positivity)]
    have := (div_le_iff₀ (show 0 < (T:ℝ) from hT)).mp hceil
    linarith

theorem meshIndex_unique {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) {n i : ℕ}
    (hi : s ∈ Ioc (mesh T n i) (mesh T n (i+1))) : i = meshIndex T n s := by
  obtain ⟨hk,hleft,hright⟩ := meshIndex_cell hT hs n
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact hi.2.not_gt (lt_of_le_of_lt ((mesh_mono T n) (Nat.succ_le_of_lt h)) hleft)
  · exact hright.not_gt (lt_of_le_of_lt ((mesh_mono T n) (Nat.succ_le_of_lt h)) hi.1)

theorem mesh_left_tendsto {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) :
    Tendsto (fun n => mesh T n (meshIndex T n s)) atTop (𝓝[<] s) := by
  have hlow (n : ℕ) : (s:ℝ)-(T:ℝ)/(n+1) ≤ (mesh T n (meshIndex T n s):ℝ) := by
    have h := NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.2
    have he := mesh_step T n (meshIndex T n s)
    linarith
  have hhigh (n : ℕ) : (mesh T n (meshIndex T n s):ℝ) ≤ (s:ℝ) :=
    NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.1.le
  have hl := (tendsto_const_nhds (x:=(s:ℝ))).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (T:ℝ))
  have hl' : Tendsto (fun n : ℕ => (s:ℝ)-(T:ℝ)/(n+1)) atTop (𝓝 (s:ℝ)) := by
    simpa only [mul_zero,sub_zero,div_eq_mul_inv,one_mul] using hl
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hl' tendsto_const_nhds hlow hhigh),?_⟩
  exact Eventually.of_forall fun n => (meshIndex_cell hT hs n).2.1

theorem mesh_right_tendsto {T s : ℝ≥0} (hT : 0 < T) (hs : s ∈ Ioc 0 T) :
    Tendsto (fun n => mesh T n (meshIndex T n s+1)) atTop (𝓝[≥] s) := by
  have hlow (n : ℕ) : (s:ℝ) ≤ (mesh T n (meshIndex T n s+1):ℝ) :=
    NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.2
  have hhigh (n : ℕ) : (mesh T n (meshIndex T n s+1):ℝ) ≤ (s:ℝ)+(T:ℝ)/(n+1) := by
    have h := NNReal.coe_le_coe.mpr (meshIndex_cell hT hs n).2.1.le
    have he := mesh_step T n (meshIndex T n s)
    linarith
  have hh := (tendsto_const_nhds (x:=(s:ℝ))).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (T:ℝ))
  have hh' : Tendsto (fun n : ℕ => (s:ℝ)+(T:ℝ)/(n+1)) atTop (𝓝 (s:ℝ)) := by
    simpa only [mul_zero,add_zero,div_eq_mul_inv,one_mul] using hh
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh' hlow hhigh),?_⟩
  exact Eventually.of_forall fun n => (meshIndex_cell hT hs n).2.2

theorem meshIndex_meas (T : ℝ≥0) (n : ℕ) : Measurable (meshIndex T n) := by
  unfold meshIndex
  exact (measurable_of_countable (fun k : ℕ => k-1)).comp
    (((measurable_coe_nnreal_real.mul_const ((n:ℝ)+1)).div_const (T:ℝ)).nat_ceil)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.meshIndex_cell
#print axioms G04.Dual.Grid.meshIndex_unique
#print axioms G04.Dual.Grid.mesh_left_tendsto
#print axioms G04.Dual.Grid.mesh_right_tendsto
#print axioms G04.Dual.Grid.meshIndex_meas
