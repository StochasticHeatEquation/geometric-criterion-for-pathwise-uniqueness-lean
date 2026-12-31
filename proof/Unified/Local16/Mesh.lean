import Unified.StopGrid

/-! Deterministic grids with left-open cells. Each positive time in
the interval is approached strictly from the left and weakly from the right. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {s t r : ℝ≥0}

def mesh (s t : ℝ≥0) (n k : ℕ) := min t (max s ((k : ℝ≥0)/(n+1)))
def ticks (r : ℝ≥0) (n : ℕ) := ⌈r * (n+1)⌉₊
def cell (r : ℝ≥0) (n : ℕ) := ticks r n - 1

theorem mesh_mono (s t : ℝ≥0) (n : ℕ) : Monotone (mesh s t n) := by
  intro i j h
  unfold mesh
  gcongr

theorem mesh_mem (hst : s ≤ t) (n k : ℕ) : mesh s t n k ∈ Icc s t :=
  ⟨le_min hst (le_max_left _ _),min_le_left ..⟩

theorem mesh_zero (hst : s ≤ t) (n : ℕ) : mesh s t n 0 = s := by simp [mesh,hst]

theorem mesh_end (s t : ℝ≥0) (n : ℕ) : mesh s t n (ticks t n) = t :=
  min_eq_left (le_max_of_le_right ((le_div_iff₀ (by positivity : (0:ℝ≥0)<n+1)).mpr
    (Nat.le_ceil _)))

theorem cell_next (hr : 0 < r) (n : ℕ) : cell r n + 1 = ticks r n :=
  Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos hr (by positivity)))

theorem cell_mem (hr : r ∈ Ioc s t) (n : ℕ) :
    cell r n ∈ Finset.range (ticks t n) := by
  have hp := (show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1
  rw [Finset.mem_range,← Nat.succ_le_iff,Nat.succ_eq_add_one,cell_next hp]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hr.2 (by positivity))

theorem mesh_cell (hr : r ∈ Ioc s t) (n : ℕ) :
    mesh s t n (cell r n) < r ∧ r ≤ mesh s t n (cell r n+1) ∧
    mesh s t n (cell r n+1) ≤ mesh s t n (cell r n) + 1/((n:ℝ≥0)+1) := by
  have hp := (show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1
  have hn : (0:ℝ≥0)<n+1 := by positivity
  have h : (cell r n : ℝ≥0) / (n+1) < r := (div_lt_iff₀ hn).mpr
    (Nat.lt_ceil.mp (show cell r n < ticks r n by rw [← cell_next hp]; exact Nat.lt_succ_self _))
  have h₁ := max_lt hr.1 h
  have h₂ := h₁.le.trans hr.2
  unfold mesh
  rw [min_eq_right h₂]
  refine ⟨h₁,le_min hr.2 (le_max_of_le_right ?_),(min_le_right ..).trans ?_⟩
  · rw [cell_next hp]
    exact (le_div_iff₀ hn).mpr (Nat.le_ceil _)
  · rw [Nat.cast_add,Nat.cast_one,add_div]
    exact max_le ((le_max_left ..).trans le_self_add) (add_le_add (le_max_right ..) le_rfl)

theorem mesh_limits (hr : r ∈ Ioc s t) :
    Tendsto (fun n => mesh s t n (cell r n)) atTop (𝓝[<] r) ∧
    Tendsto (fun n => mesh s t n (cell r n+1)) atTop (𝓝[≥] r) := by
  have he : Tendsto (fun n : ℕ => (1:ℝ≥0)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (tendsto_const_nhds (x := r)).sub he
  have hu := (tendsto_const_nhds (x := r)).add he
  rw [tsub_zero] at hl
  rw [add_zero] at hu
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (mesh_cell hr n).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => tsub_le_iff_right.mpr ((mesh_cell hr n).2.1.trans (mesh_cell hr n).2.2))
      (fun n => (mesh_cell hr n).1.le)
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (mesh_cell hr n).2.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (mesh_cell hr n).2.1)
      (fun n => (mesh_cell hr n).2.2.trans (add_le_add (mesh_cell hr n).1.le le_rfl))

end Unified.Local16
