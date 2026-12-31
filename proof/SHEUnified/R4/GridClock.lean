import Unified.Theory12.BandField

noncomputable section
open MeasureTheory Filter Topology Set Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

/-- Equally spaced times with step 1/(n+1). -/
def meshTime (n j : ℕ) : ℝ≥0 := (j:ℝ≥0) / ((n:ℝ≥0)+1)

def meshFloor (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ) * ((n:ℝ)+1)⌋₊

theorem mesh_coe (n j : ℕ) : (meshTime n j : ℝ) = (j:ℝ) / ((n:ℝ)+1) := by
  simp [meshTime]

theorem mesh_step (n j : ℕ) :
    (meshTime n (j+1) : ℝ) = (meshTime n j : ℝ) + width n := by
  rw [mesh_coe,mesh_coe,Nat.cast_add_one,add_div]
  rfl

theorem mesh_mono (n : ℕ) : Monotone (meshTime n) := by
  intro i j h
  rw [← NNReal.coe_le_coe,mesh_coe,mesh_coe]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem meshFloor_mono (n : ℕ) : Monotone (meshFloor n) := by
  intro s t h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (by positivity))

theorem mesh_bracket (n : ℕ) (t : ℝ≥0) :
    meshTime n (meshFloor n t) ≤ t ∧ t < meshTime n (meshFloor n t+1) := by
  constructor
  · rw [← NNReal.coe_le_coe,mesh_coe,div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  · rw [← NNReal.coe_lt_coe,mesh_coe,lt_div_iff₀ (by positivity)]
    exact Nat.lt_of_floor_lt (Nat.lt_succ_self _)

theorem mesh_in_interval {a b : ℝ≥0} {n j : ℕ} (ha : meshFloor n a + 1 ≤ j)
    (hb : j < meshFloor n b + 1) : meshTime n j ∈ Ioc a b :=
  ⟨(mesh_bracket n a).2.trans_le (mesh_mono n ha),
    (mesh_mono n (Nat.le_of_lt_succ hb)).trans (mesh_bracket n b).1⟩

theorem mesh_horizon (n : ℕ) (t : ℝ≥0) :
    ((meshFloor n t + 1 : ℕ) : ℝ) * width n ≤ (t:ℝ) + 1 := by
  have hlo := NNReal.coe_le_coe.mpr (mesh_bracket n t).1
  have hw : width n ≤ 1 := by
    rw [width,div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have he : ((meshFloor n t + 1 : ℕ) : ℝ) * width n =
      (meshTime n (meshFloor n t+1) : ℝ) := by
    rw [mesh_coe,width,mul_one_div]
  rw [he,mesh_step]
  exact add_le_add hlo hw

theorem mesh_limits (t : ℝ≥0) :
    Tendsto (fun n => meshTime n (meshFloor n t)) atTop (𝓝 t) ∧
    Tendsto (fun n => meshTime n (meshFloor n t+1)) atTop (𝓝 t) := by
  have hleft : Tendsto (fun n => (meshTime n (meshFloor n t) : ℝ)) atTop (𝓝 (t:ℝ)) := by
    have low : Tendsto (fun n => (t:ℝ) - width n) atTop (𝓝 (t:ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (t:ℝ))).sub width_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => ?_) (fun n => NNReal.coe_le_coe.mpr (mesh_bracket n t).1)
    have e := NNReal.coe_lt_coe.mpr (mesh_bracket n t).2
    rw [mesh_step] at e
    linarith
  refine ⟨NNReal.tendsto_coe.mp hleft,NNReal.tendsto_coe.mp ?_⟩
  simpa only [mesh_step,add_zero] using hleft.add width_lim

end SHEUnified.R4
