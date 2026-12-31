import Unified.Local18.GridTime
import Unified.Local18.SliceTime

/-! The predictable field gives both window readings for a.e. time
along almost every path. The zero full reading is handled separately. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

theorem physical_index (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 (stepTime n/2)) :
    stepIndex n s.toNNReal = (1-stepTime n+s).toNNReal ∧
    1-(stepIndex n s.toNNReal:ℝ) = stepTime n-s ∧ (stepIndex n s.toNNReal:ℝ) < 1 := by
  have ht : (s.toNNReal:ℝ) ≤ stepTime n/2 := by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2
  obtain ⟨hr,h⟩ := index_early n ht
  rw [Real.coe_toNNReal s hs.1.le] at hr
  exact ⟨by rw [← hr,Real.toNNReal_coe],by rw [hr]; ring,h⟩

omit [IsProbabilityMeasure P] in
theorem physical_density {α : ℝ} (h : Paths.PathData P F α μ X u) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 (stepTime n/2)),
      (X (stepIndex n s.toNNReal) ω : Measure ℝ) =
        Paths.densityMeasure (u (1-stepTime n+s).toNNReal ω) := by
  have ht : MeasurePreserving (fun s => 1-stepTime n+s)
      (volume.restrict (Ioc 0 (stepTime n/2))) (volume.restrict
        (Ioc (1-stepTime n) (1-stepTime n+stepTime n/2))) := by
    simpa only [Resolve.Occup.times,half_real] using translation (1-stepTime n) (halfCut n)
  have sub : Ioc (1-stepTime n) (1-stepTime n+stepTime n/2) ⊆ Ioc 0 ((1:ℝ≥0):ℝ) := by
    apply Ioc_subset_Ioc (sub_nonneg.mpr (stepTime_le n))
    rw [NNReal.coe_one]
    linarith [stepTime_pos n]
  filter_upwards [Mild.current_density h 1] with ω hw
  filter_upwards [ht.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset sub hw),
    ae_restrict_mem measurableSet_Ioc] with s e hs
  rw [(physical_index n hs).1]
  exact e

theorem kernel_window_meas (a b R : ℝ) (k : ℕ) :
    Measurable (fun z : ℝ × ℝ => windowHeat (heatWindow a b R k) z.1 z.2) :=
  Absorption.joint_heat.comp (measurable_const (a := windowLaw a b R k) |>.prodMk measurable_id)

theorem kernel_window_bound (A : Set ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 ≤ windowHeat A t y ∧ windowHeat A t y ≤ 1 :=
  ⟨integral_nonneg fun _ => heatKernel_nonneg _ _,(setIntegral_le_integral
    (integrable_heatKernel_sub ht y) (ae_of_all _ fun _ => heatKernel_nonneg _ _)).trans_eq
      (integral_heatKernel_sub ht y)⟩

theorem density_reading {η : FM} {v : ℝ → ℝ≥0} (hv : Measurable v)
    (he : (η : Measure ℝ) = Paths.densityMeasure v) (a b R : ℝ) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (heatRead (heatWindow a b R k) t η) =
      ∫⁻ y, (v y : ℝ≥0∞) * ENNReal.ofReal (windowHeat (heatWindow a b R k) t y) := by
  have m : Measurable (windowHeat (heatWindow a b R k) t) :=
    (kernel_window_meas a b R k).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (windowHeat (heatWindow a b R k) t) (η : Measure ℝ) := by
    refine Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    have h := kernel_window_bound (heatWindow a b R k) ht y
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  rw [heatRead_pair _ ht,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => (kernel_window_bound _ ht y).1),he,Paths.densityMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hv.coe_nnreal_ennreal m.ennreal_ofReal]
  rfl

end Unified.Local18
