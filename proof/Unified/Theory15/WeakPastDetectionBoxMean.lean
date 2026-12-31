import G10Drift.Actual
import Unified.Theory15.WeakPastDetectionHits
import Unified.Theory15.WeakPastDetectionRead

/-! Recurrence on the actual dyadic zoom chain. A uniform first moment
suffices. The affine one-step estimate gives that moment by induction,
without a radius or an eigenfunction. -/
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open SHEUnified.Group10Drift
universe v
variable {K : Law} {α γ : ℝ}

theorem boundary_return_step (actual : actualLaw.{v} K α γ) :
    ∃ b ∈ Ioo (0:ℝ) 1, (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) ∧
    ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
      (∀ ν : FM, ¬ CriticalGeometry.hitBox M ν →
        readQ K focus (powerIndex α γ) b wide ν ≤ b * Real.sqrt b * wide ν) ∧
      ∀ ν : FM, readQ K focus (powerIndex α γ) b wide ν ≤
        (b * Real.sqrt b) * wide ν + C := by
  obtain ⟨⟨t,ht,steps⟩,_⟩ := actual_for_width actual (le_refl (128:ℝ))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ht.1 (by norm_num : (1/2:ℝ) < 1)
  have hn' : 1 ≤ n := by
    by_contra! small
    have e : n = 0 := by omega
    rw [e,pow_zero] at hn
    exact lt_asymm hn ht.2
  let b := (1/2:ℝ)^n
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨M,C,hm,hc,uniform⟩ := steps b ⟨bp,hn.le⟩
  have off := (uniform (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨by norm_num,by norm_num⟩).2.2
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  have bound (ν : FM) : readQ K focus (powerIndex α γ) b wide ν ≤
      b * Real.sqrt b * wide ν + (region M).indicator (fun _ => C) ν := by
    have h := off ν
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add bp,
      Real.rpow_one,← Real.sqrt_eq_rpow] at h
    rw [← full_read mw]
    exact h
  refine ⟨b,⟨bp,hn.trans ht.2⟩,⟨n,hn',rfl⟩,M,C,hm,hc,?_,?_⟩
  · intro ν h
    have ne : ν ∉ region M := h
    simpa only [indicator_of_notMem ne,add_zero] using bound ν
  intro ν
  refine (bound ν).trans (add_le_add le_rfl ?_)
  by_cases h : ν ∈ region M
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  exact hc

end Unified.Local17.Physical

namespace Unified.Theory15
open CriticalGeometry
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ k b T C : ℝ}

set_option maxHeartbeats 1500000 in
theorem boundary_drift_uniform_mean (path : Paths.PathData P F α μ X u)
    (mean : backwardHeat P F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (scale : zoomKernel K k) (ht : 0 < T) (hb : b ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ C)
    (aff : ∀ ν : FM, unitQ K k b (wide 128) ν ≤ b * Real.sqrt b * wide 128 ν + C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, ∀ j : ℕ, Integrable (driftWeight X k T b x j) P ∧
      (∫ w, driftWeight X k T b x j w ∂P) ≤ A := by
  let q := b * Real.sqrt b
  have qp : 0 ≤ q := mul_nonneg hb.1.le (Real.sqrt_nonneg _)
  have ql : q < 1 := (mul_le_of_le_one_right hb.1.le
    ((Real.sqrt_le_sqrt hb.2.le).trans_eq Real.sqrt_one)).trans_lt hb.2
  let S := startBound μ k T 128 (1/4)
  let A := max S (C/(1-q))
  have pos := sub_pos.mpr ql
  have ha : 0 ≤ A := (div_nonneg hc pos.le).trans (le_max_right _ _)
  have stable : q*A+C ≤ A := by
    have h : C ≤ A * (1-q) := (div_le_iff₀ pos).mp (le_max_right _ _)
    nlinarith
  have mf : Measurable (wide 128) := weightMeas (by norm_num : (0:ℝ)<128) (1/4)
  have bp := hb.1
  have int (x : ℝ) (j : ℕ) : Integrable (driftWeight X k T b x j) P :=
    dominatedObservation path.adapted path.initial mean mf (fun ν => ⟨wideNonneg _ _,le_rfl⟩)
      (show 0 < T*b^j by positivity) k T x
  refine ⟨A,ha,?_⟩
  intro x j
  refine ⟨int x j,?_⟩
  induction j with
  | zero =>
    have cmp : driftWeight X k T b x 0 ≤ᵐ[P] fun _ => A := by
      filter_upwards [path.initial] with w hw
      unfold driftWeight atZoom
      rw [pow_zero,mul_one,sub_self,Real.toNNReal_zero,hw]
      have bound : wide 128 (zoomState μ T k x) ≤ S :=
        startPowerBound μ k x ht (by norm_num) (by norm_num)
      exact bound.trans (le_max_left _ _)
    have h := integral_mono_ae (int x 0) (integrable_const _) cmp
    rwa [integral_const,probReal_univ,one_smul] at h
  | succ j ih =>
    have hu : 0 < T*b^j := by positivity
    have top : T*b^j ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ bp.le hb.2.le)
    have e : T*b^(j+1) = T*b^j*b := by rw [pow_succ,mul_assoc]
    have le : T*b^(j+1) ≤ T*b^j := e.trans_le (mul_le_of_le_one_right hu.le hb.2.le)
    have eq : T*b^(j+1)/(T*b^j) = b := by rw [e,mul_div_cancel_left₀ _ hu.ne']
    have cond := zoomConditional path.adapted tr scale mf (by positivity) le top x (int x (j+1))
    rw [eq] at cond
    have cmp : P[driftWeight X k T b x (j+1) | F (T-T*b^j).toNNReal] ≤ᵐ[P]
        fun w => q * driftWeight X k T b x j w + C :=
      cond.mono fun _ h => h.trans_le (aff _)
    have h := integral_mono_ae integrable_condExp
      (((int x j).const_mul q).add (integrable_const C)) cmp
    simp only [Pi.add_apply] at h
    rw [integral_condExp (F.le _),integral_add ((int x j).const_mul q) (integrable_const C),
      integral_const_mul,integral_const,probReal_univ,one_smul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left ih qp) le_rfl).trans stable)

end Unified.Theory15
end

#check @Unified.Local17.Physical.boundary_return_step
#print axioms Unified.Local17.Physical.boundary_return_step
#check @Unified.Theory15.boundary_drift_uniform_mean
#print axioms Unified.Theory15.boundary_drift_uniform_mean
