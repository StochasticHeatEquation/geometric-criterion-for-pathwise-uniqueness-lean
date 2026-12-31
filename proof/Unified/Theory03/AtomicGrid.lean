import Unified.Theory03.AtomicCover

open MeasureTheory Set Filter SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {η : FiniteMeasure ℝ}
    {b d k γ c C : ℝ}

open scoped Pointwise

/-- Use the ceiling so the last closed piece still has positive length. -/
def gapCount (l u b : ℝ) : ℕ := ⌈(u-l) / Real.sqrt b⌉₊

def gapCell (l u b : ℝ) (j : Fin (gapCount l u b)) : Set ℝ :=
  Icc (l + (j.val:ℝ) * Real.sqrt b) (min u (l + ((j.val:ℝ)+1) * Real.sqrt b))

/-- Exact enlargement A₀ in difference-survival. -/
def gapWindow (l u R b : ℝ) (j : Fin (gapCount l u b)) : Set ℝ :=
  gapCell l u b j + Ioo (-(4*R*Real.sqrt b)) (4*R*Real.sqrt b)

variable {l u : ℝ}

theorem gap_count_le (hb : 0 < b) (h : l < u) :
    (gapCount l u b:ℝ) ≤ (1+(u-l)) * (1 + b^(-(1/2:ℝ))) := by
  have hs := Real.sqrt_pos.mpr hb
  have hu := sub_pos.mpr h
  unfold gapCount
  apply (Nat.ceil_lt_add_one (div_nonneg hu.le hs.le)).le.trans
  rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  nlinarith [inv_pos.mpr hs]

theorem gap_cover (hb : 0 < b) (h : l < u) :
    Ioo l u ⊆ ⋃ j, gapCell l u b j ∧
    ∀ j, gapCell l u b j ⊆ closure (Ioo l u) ∧
      ∃ s t, gapCell l u b j = Icc s t ∧ s < t ∧ t-s ≤ Real.sqrt b := by
  have hs := Real.sqrt_pos.mpr hb
  constructor
  · intro y hy
    have ha : 0 < (y-l)/Real.sqrt b := div_pos (sub_pos.mpr hy.1) hs
    have hj : ⌊(y-l)/Real.sqrt b⌋₊ < gapCount l u b :=
      Nat.lt_ceil.mpr ((Nat.floor_le ha.le).trans_lt
        (div_lt_div_of_pos_right (sub_lt_sub_right hy.2 l) hs))
    refine mem_iUnion.mpr ⟨⟨_,hj⟩, ?_⟩
    have hl := (le_div_iff₀ hs).mp (Nat.floor_le ha.le)
    have hr := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((y-l)/Real.sqrt b))
    simp only [gapCell, mem_Icc, le_min_iff]
    exact ⟨by linarith, hy.2.le, by linarith⟩
  intro j
  have hu : (j.val:ℝ)*Real.sqrt b < u-l := (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp j.isLt)
  constructor
  · rw [closure_Ioo h.ne]
    exact Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (min_le_left _ _)
  unfold gapCell
  refine ⟨_,_,rfl,lt_min (by linarith) (by linarith),?_⟩
  linarith [min_le_right u (l + ((j.val:ℝ)+1) * Real.sqrt b)]

theorem gap_enlarged_cell (hb : 0 < b) (h : l < u) (R : ℝ)
    (j : Fin (gapCount l u b)) (y : ℝ) (hy : y ∈ gapWindow l u R b j) :
    ∃ z ∈ closure (Ioo l u), |z-y| ≤ 4*R*Real.sqrt b := by
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  refine ⟨z, (gap_cover hb h).2 j |>.1 hz, ?_⟩
  rw [show z-(z+w) = -w by ring, abs_neg]
  exact abs_le.mpr ⟨hw.1.le,hw.2.le⟩

#check gapCount
#print axioms gapCount
#check gapCell
#print axioms gapCell
#check gapWindow
#print axioms gapWindow
#check gap_count_le
#print axioms gap_count_le
#check gap_cover
#print axioms gap_cover
#check gap_enlarged_cell
#print axioms gap_enlarged_cell
end Unified.Theory03.Forward
