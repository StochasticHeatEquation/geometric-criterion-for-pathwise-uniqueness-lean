import Unified.Local16.StrongEvolutionActual
import Unified.Local16.StrongWhiteActual
import Unified.BridgeRestart

/- Compatibility between the shifted weak-equation drivers and the
canonical rational arrays at an arbitrary deterministic real cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local16.Strong
open Group17.StableArray
open G23.JointLaw (whiteRecord cell)
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {δ : Index}

theorem white_record_shift (W : WhiteNoise P F) (r : ℝ≥0) :
    whiteRecord (Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)) =ᵐ[P] futureWhite W r := by
  suffices h : ∀ i : Sheet .all, ∀ᵐ w ∂P,
      whiteRecord (Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)) w i =
      futureWhite W r w i from (ae_all_iff.mpr h).mono fun _ h => funext h
  intro i
  have hst : startQ i.val ≤ stopQ i.val :=
    Real.toNNReal_mono (Rat.cast_le.mpr i.property.2.1.le)
  have hh := Shift.random_rect W (τ:=fun _ => r) (at_stop F r) (cell i)
    (startQ i.val) (stopQ i.val) hst
  have hk := Shift.cell_rect W (cell i) (r + startQ i.val) (r + stopQ i.val)
    (add_le_add_right hst _)
  filter_upwards [hh,hk] with w hw hw'
  exact congrArg (Real.sqrt 2 * ·) (hw.trans hw'.symm)

omit m in
theorem shifted_rect_eq (δ : Index) (r : ℝ≥0) (i : Address .all) :
    Shift.pushed r (asWindow δ i).carrier = (shiftedWindow δ r i).carrier := by
  ext p
  rw [Shift.pushed_iff]
  have hp : 0 ≤ (i.val.1.1:ℝ) := by exact_mod_cast i.property.1
  have aux : (0 < p.1 - r ∧ ((p.1-r:ℝ≥0):ℝ) ∈ Ioc (i.val.1.1:ℝ) (i.val.2.1:ℝ)) ↔
      (p.1:ℝ) ∈ Ioc ((r:ℝ)+(i.val.1.1:ℝ)) ((r:ℝ)+(i.val.2.1:ℝ)) := by
    constructor
    · rintro ⟨h,h₁,h₂⟩
      have H : (p.1:ℝ) = (r:ℝ) + ((p.1-r:ℝ≥0):ℝ) := by
        rw [← NNReal.coe_add,add_tsub_cancel_of_le (tsub_pos_iff_lt.mp h).le]
      rw [H]
      exact ⟨add_lt_add_right h₁ _,add_le_add_right h₂ _⟩
    · rintro ⟨h₁,h₂⟩
      have h : r < p.1 := NNReal.coe_lt_coe.mp
        (lt_of_le_of_lt (le_add_of_nonneg_right hp) h₁)
      have H : (p.1:ℝ) = (r:ℝ) + ((p.1-r:ℝ≥0):ℝ) := by
        rw [← NNReal.coe_add,add_tsub_cancel_of_le h.le]
      exact ⟨tsub_pos_of_lt h,by linarith,by linarith⟩
  simp only [asWindow,shiftedWindow,Group17.StableArray.rect,shiftedRect,mem_prod,
    mem_preimage]
  rw [← and_assoc,aux]

theorem marked_count_shift (D : MarkedPRM δ P F) (r : ℝ≥0) (i : Address .all) :
    (Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)).count (asWindow δ i) =ᵐ[P]
      D.count (shiftedWindow δ r i) := by
  let J := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
  filter_upwards [J.version (asWindow δ i),D.version (shiftedWindow δ r i)] with w h k
  change Shift.shiftedMeasure D r w (asWindow δ i).carrier = _ at h
  rw [Shift.shiftedMeasure_eval D _ _ (asWindow δ i).measurable,shifted_rect_eq] at h
  exact Nat.cast_injective (R:=ℝ≥0∞) (h.symm.trans k)

theorem marked_box_shift (D : MarkedPRM δ P F) (r s t : ℝ≥0) (x y : ℝ) :
    boxValue (Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)) s t x y =ᵐ[P]
      boxValue D (r+s) (r+t) x y := by
  let J := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
  let H := fun z : Ω × Point => boxMark (r+s) (r+t) x y z.2
  let I := (exists_box D (r+s) (r+t) x y).choose
  have hi : Compensated D H I := (exists_box D (r+s) (r+t) x y).choose_spec
  have hh : (futureSet r univ).indicator H = H := by
    funext z
    by_cases hz : r < z.2.1
    · exact indicator_of_mem (show z ∈ futureSet r (univ : Set Ω) from ⟨hz,mem_univ _⟩) H
    have hn : ¬ r+s < z.2.1 := fun h => hz (lt_of_le_of_lt le_self_add h)
    simp [futureSet,hz,H,boxMark,mem_Ioc,hn]
  have eq : Shift.shifted (fun _ => r) H = (fun z => boxMark s t x y z.2) := by
    funext z
    simp [Shift.shifted,Shift.translate,H,boxMark,indicator,mem_Ioc]
  have hk := hi.after r
  rw [hh] at hk
  have hz := hi.unique hk
  have hj := Shift.jump_shift (τ:=fun _ => r) (at_stop F r) hi
  rw [eq] at hj
  have hy := (exists_box J s t x y).choose_spec.unique hj
  filter_upwards [hz,hy] with w h k
  have h0 : I r w = 0 := by simpa using h r
  exact (k t).trans (by change I (r+t) w - I r w = I (r+t) w; rw [h0,sub_zero])

theorem marked_record_shift (D : MarkedPRM δ P F) (r : ℝ≥0) :
    fullArray (Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)) .all =ᵐ[P]
      futureArray D r := by
  have h₁ := ae_all_iff.mpr fun i : Sheet .all =>
    marked_box_shift D r (startQ i.val) (stopQ i.val) i.val.2.1 i.val.2.2
  have h₂ := ae_all_iff.mpr (marked_count_shift D r)
  filter_upwards [h₁,h₂] with w h k
  exact Prod.ext (funext h) (funext fun i => congrArg (fun n : ℕ => (n:ℝ)) (k i))

end Unified.Local16.Strong
