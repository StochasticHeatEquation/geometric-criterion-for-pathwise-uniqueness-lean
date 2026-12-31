import Unified.Theory14.KilledProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

theorem field_eq (x : Profile) (hx : Nonneg D x) (i : ↥D) :
    field L (power L) (inside x) i = rawDrift L x i.val := by
  simp only [field,lap,outside,inside,power,max_eq_left (hx _ i.property),rawDrift,first]
  split_ifs <;> rfl

theorem raw_cont (i : ℤ) : Continuous (fun x : Profile => rawDrift L x i) := by
  have hp : Continuous (fun x : Profile => x i ^ L.α) :=
    (continuous_apply i).rpow_const (fun _ => Or.inr (zero_le_one.trans L.hα.le))
  have hk (k : ℤ) : Continuous (fun x : Profile => if k ∈ D then x k else 0) := by
    by_cases h : k ∈ D
    · simp only [h,ite_true]
      exact continuous_apply k
    · simp only [h,ite_false]
      exact continuous_const
  exact ((((hk (i-1)).add (hk (i+1))).sub (continuous_const.mul (continuous_apply i))).div_const
    (2 * L.l ^ 2)).sub (continuous_const.mul hp)

theorem derivative (x : Profile) (i : ℤ) (hi : i ∈ D) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => move L u.toNNReal x i)
      (rawDrift L (move L r.toNNReal x) i) r := by
  let T := r.toNNReal + 1
  have hu : r < (T : ℝ) := by simp [T,Real.coe_toNNReal r hr.le]
  let j : ↥D := ⟨i,hi⟩
  have h := (solves L (inside x) T r ⟨hr.le,hu.le⟩ j).hasDerivAt (Icc_mem_nhds hr hu)
  rw [← field_eq L _ (move_pos L _ _) j,inside_move,evolve,Real.coe_toNNReal r hr.le]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with u hu
  rw [move,dite_eq_left hi,evolve,Real.coe_toNNReal u (le_of_lt hu)]

theorem integrable (t : ℝ≥0) (x : Profile) (i : ℤ) :
    Integrable (fun u => rawDrift L (move L u x) i) (dt t) := by
  have h : Continuous (fun u => rawDrift L (move L u x) i) := (raw_cont L i).comp (move_cont L x)
  rw [dt,integrable_map_measure h.aestronglyMeasurable measurable_real_toNNReal.aemeasurable]
  exact (h.comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The exact clock of the lattice dual, including t = 0. -/
theorem coordinate (t : ℝ≥0) (x : Profile) (hx : Nonneg D x) (i : ℤ) (hi : i ∈ D) :
    move L t x i = x i + ∫ u, rawDrift L (move L u x) i ∂dt t := by
  have h : Continuous (fun u => rawDrift L (move L u x) i) := (raw_cont L i).comp (move_cont L x)
  have hc := ((continuous_apply i).comp (move_cont L x)).comp continuous_real_toNNReal
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f := fun r : ℝ => move L r.toNNReal x i)
    (f' := fun r : ℝ => rawDrift L (move L r.toNNReal x) i)
    t.coe_nonneg hc.continuousOn
    (fun r hr => (derivative L x i hi r hr.1).hasDerivWithinAt)
    ((h.comp continuous_real_toNNReal).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le t.coe_nonneg,show (0 : ℝ).toNNReal = 0 by simp,
    Real.toNNReal_coe,move_zero L x hx] at e
  rw [dt,integral_map measurable_real_toNNReal.aemeasurable h.aestronglyMeasurable]
  rw [e,add_comm,sub_add_cancel]
end Unified.Theory14.Killed
