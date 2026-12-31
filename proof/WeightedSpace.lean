import WeightedCells

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

variable {w : I → ℝ}

def stepTile (M : Model I) (i : I) :=
  Ico (Unified.Theory11.cell M i) (Unified.Theory11.cell M i + M.l)

theorem tile_unique {i j : I} {y : ℝ} (hi : y ∈ stepTile M i) (hj : y ∈ stepTile M j) :
    i = j := by
  have aux (u v : I) (hu : y ∈ stepTile M u) (hv : y ∈ stepTile M v)
      (h : u.val < v.val) : False := by
    have h' : (u.val:ℝ)+1 ≤ (v.val:ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    have he := mul_le_mul_of_nonneg_right h' M.hl.le
    rw [add_mul,one_mul] at he
    exact (not_lt_of_ge (le_trans he hv.1)) hu.2
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (aux i j hi hj h).elim
  · exact Subtype.ext h
  · exact (aux j i hj hi h).elim

theorem tile_eq (M : Model I) (i : I) : stepTile M i =
    Ico (Unified.Theory11.cell M i) (Unified.Theory11.cell M i + M.l) := rfl

theorem field_power (M : Model I) (X : Ω → Unified.Theory11.Path I) (w : I → ℝ)
    (α : Stable.Index) (ω : Ω) (ht : 0 < t) (y : ℝ) :
    ‖cellField M X w ω t y‖ₑ ^ α.val =
      ∑ i, (stepTile M i).indicator
        (fun _ : ℝ => ‖w i * (amp M i (X ω) t / M.l)‖ₑ ^ α.val) y := by
  simp only [cellField,Finset.sum_apply]
  have zero (i : I) (hh : y ∉ stepTile M i) : siteRate M i X ω t y = 0 := by
    unfold siteRate
    exact if_neg (fun h => hh h.2)
  by_cases h : ∃ i, y ∈ stepTile M i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
      have h : y ∉ stepTile M j := fun h => hj (tile_unique h hi)
      rw [zero j h,mul_zero])]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
      Set.indicator_of_notMem (fun h => hj (tile_unique h hi)) _)]
    rw [Set.indicator_of_mem hi]
    have e : siteRate M i X ω t y = amp M i (X ω) t / M.l :=
      if_pos (And.intro ht hi)
    rw [e]
  · push Not at h
    simp only [zero _ (h _),mul_zero,
      Set.indicator_of_notMem (h _),Finset.sum_const_zero,eNorm_zero,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans α.property.1)]

theorem space_power (M : Model I) (X : Ω → Unified.Theory11.Path I) (w : I → ℝ)
    (α : Stable.Index) (ω : Ω) (ht : 0 < t) :
    (∫⁻ y, ‖cellField M X w ω t y‖ₑ ^ α.val) =
      ∑ i, ENNReal.ofReal M.l * ‖w i * (amp M i (X ω) t / M.l)‖ₑ ^ α.val := by
  simp_rw [field_power M X w α ω ht]
  have hm (i : I) : Measurable ((stepTile M i).indicator (fun _ : ℝ =>
      ‖w i * (amp M i (X ω) t / M.l)‖ₑ ^ α.val)) :=
    measurable_const.indicator measurableSet_Ico
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stepTile,lintegral_indicator measurableSet_Ico,setLIntegral_const,
    Real.volume_Ico,add_sub_cancel_left,mul_comm]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.tile_unique
#print axioms Unified.Theory12.DC30.tile_unique
#check Unified.Theory12.DC30.field_power
#print axioms Unified.Theory12.DC30.field_power
#check Unified.Theory12.DC30.space_power
#print axioms Unified.Theory12.DC30.space_power
