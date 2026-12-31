import Unified.Local18.NearExpand

/-! Compare the two readings at one good physical time. If the
larger reading is zero, inclusion gives a zero smaller reading, with
no need to divide by it. -/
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

variable {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ} {ω : Ω} {s : ℝ}

theorem heat_inclusion (a b : ℝ) (hr : 4 ≤ R) (n : ℕ) :
    heatWindow a b R (n+1) ⊆ heatWindow a b R n := by
  have hm := mul_le_mul_of_nonneg_left (dyadic_sqrt n) (show 0 ≤ R by linarith)
  have hp := mul_nonneg (show 0 ≤ R by linarith) (Real.sqrt_nonneg (stepTime n))
  exact fun _ hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩

omit m in
theorem reading_step (X : Paths.Process Ω) (a b R : ℝ) (k : ℕ)
    (hs : s ∈ Ioc 0 (stepTime n/2)) (ω : Ω) :
    reading (heatWindow a b R k) (stepIndex n s.toNNReal) (X (stepIndex n s.toNNReal) ω) =
      heatRead (heatWindow a b R k) (stepTime n-s) (X (stepIndex n s.toNNReal) ω) := by
  rw [reading,ite_eq_left (physical_index n hs).2.2,(physical_index n hs).2.1]

omit m in
theorem far_at_cut (a b R d j C : ℝ) (g : HeatGrid) (n k : ℕ)
    (hs : s ∈ Ioc 0 (stepTime n/2))
    (hv : Measurable (u (1-stepTime n+s).toNNReal ω))
    (he : (X (stepIndex n s.toNNReal) ω : Measure ℝ) =
      Paths.densityMeasure (u (1-stepTime n+s).toNNReal ω)) :
    (∫⁻ y, farTerm X u a b R d j C g n k (ω,s,y)) ≤
      cutRead X a b R d j C g n (heatWindow a b R k) ω s := by
  have ht : 0 < stepTime n-s := by linarith [hs.1,hs.2]
  unfold cutRead
  by_cases h : ω ∈ cut X a b R d j C g n s.toNNReal
  · rw [indicator_of_mem h,reading_step _ _ _ _ _ hs,density_reading hv he _ _ _ k ht]
    refine lintegral_mono fun y => mul_le_mul_left ?_ _
    exact indicator_le_self' (fun _ _ => bot_le) _
  simp [farTerm,farCharge,indicator,h]

omit m in
theorem split_at_cut (hr : 4 ≤ R) (hs : s ∈ Ioc 0 (stepTime n/2))
    (hv : Measurable (u (1-stepTime n+s).toNNReal ω))
    (he : (X (stepIndex n s.toNNReal) ω : Measure ℝ) =
      Paths.densityMeasure (u (1-stepTime n+s).toNNReal ω))
    (hb : ω ∈ cut X a b R d j C g n s.toNNReal →
      backwardWindow X a b R n s.toNNReal ω ≤ barrier d j C n) :
    cutRead X a b R d j C g n (heatWindow a b R (n+1)) ω s ≤
      (∫⁻ y, nearTerm X u a b R d j C g n (ω,s,y)) +
      ∫⁻ y, farTerm X u a b R d j C g n (n+1) (ω,s,y) := by
  have ht : 0 < stepTime n-s := by linarith [hs.1,hs.2]
  unfold cutRead
  by_cases h : ω ∈ cut X a b R d j C g n s.toNNReal
  swap
  · rw [indicator_of_notMem h]
    exact bot_le
  rw [indicator_of_mem h,reading_step _ _ _ _ _ hs]
  by_cases pos : 0 < backwardWindow X a b R n s.toNNReal ω
  swap
  · have le := le_of_not_gt pos
    simp only [backward_read,reading_step X a b R n hs] at le
    have hi : heatRead (heatWindow a b R (n+1)) (stepTime n-s) (X (stepIndex n s.toNNReal) ω) ≤ 0 :=
      le_trans (setIntegral_mono_set (HeatStart.integrable _ ht).integrableOn
        (ae_of_all _ (HeatStart.nonneg _ _)) (ae_of_all _ fun _ hx => heat_inclusion a b hr n hx)) le
    rw [ENNReal.ofReal_of_nonpos hi]
    exact bot_le
  have hh : backwardWindow X a b R n s.toNNReal ω ∈ Ioc 0 (barrier d j C n) := ⟨pos,hb h⟩
  rw [density_reading hv he _ _ _ (n+1) ht,← lintegral_add_left (near_term_meas hr h hh hv)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ nearWindow a b R n
  · rw [near_restore u hr h hh hy]
    refine le_add_right (mul_le_of_le_one_right' ?_)
    exact (ENNReal.ofReal_le_ofReal (kernel_window_bound _ ht y).2).trans_eq ENNReal.ofReal_one
  have hm : farPoint n (ω,s,y) ∈ farSite a b R n := ⟨⟨ht,sub_le_self _ hs.1.le⟩,hy⟩
  refine le_add_left ?_
  unfold farTerm farCharge
  rw [indicator_of_mem (show ω ∈ cut X a b R d j C g n s.toNNReal ∧
    farPoint n (ω,s,y) ∈ farSite a b R n from ⟨h,hm⟩)]
  exact le_rfl

end Unified.Local18
