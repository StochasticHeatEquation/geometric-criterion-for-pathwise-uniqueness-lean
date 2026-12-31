import Unified.Local18.TiltRate
import Unified.Local18.FlowCadlag
import Unified.Local18.Absorbing

/-! Pole strictly beyond the horizon, with half a unit of heat
smoothing already in the test. At the horizon its pairing is P₁μ(0). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}


def originProbe : Probe :=
  windowProbe (⟨Measure.dirac 0,inferInstance⟩ : FM) (δ := 1/2) (l := 1)
    (by norm_num) zero_lt_one

def deficit (X : Paths.Process Ω) (T s : ℝ≥0) (ω : Ω) :=
  1 - (originProbe.flow ((T:ℝ)+1/2-s)).test (X s ω)

theorem origin_heat (η : FM) :
    Gaussian.pair η (originProbe.flow (1/2)).f = evolve η 1 0 := by
  unfold Gaussian.pair evolve
  apply integral_congr_ae
  filter_upwards with y
  have hh : (0:ℝ) < 1/2 := by norm_num
  refine (probe_evolve (⟨Measure.dirac 0,inferInstance⟩ : FM) hh zero_lt_one hh y).trans ?_
  rw [one_mul,show (1:ℝ)/2+1/2=1 by norm_num]
  change (∫ x, heatKernel 1 (y-x) ∂Measure.dirac (0:ℝ)) = _
  rw [integral_dirac,sub_zero,zero_sub,heatKernel_neg]

omit m in
theorem deficit_zero_iff (X : Paths.Process Ω) (T : ℝ≥0) (ω : Ω) :
    deficit X T T ω = 0 ↔ X T ω = 0 := by
  rw [deficit,show (T:ℝ)+1/2-T=1/2 by ring,sub_eq_zero,eq_comm,Probe.test,
    Real.exp_eq_one_iff,neg_eq_zero,origin_heat,heat_zero_iff]

omit m in
theorem deficit_nonneg (X : Paths.Process Ω) (T s : ℝ≥0) (ω : Ω) :
    0 ≤ deficit X T s ω := sub_nonneg.mpr ((originProbe.flow _).bound _)

theorem deficit_ad (ad : Adapted F X) (T s : ℝ≥0) :
    Measurable[F s] (deficit X T s) :=
  measurable_const.sub ((originProbe.flow _).measurable.comp (ad _))

theorem heat_test_int (ad : Adapted F X) (T s : ℝ≥0) :
    Integrable (fun ω => (originProbe.flow ((T:ℝ)+1/2-s)).test (X s ω)) P :=
  .of_bound (((originProbe.flow _).measurable.comp
    ((ad s).mono (F.le s) le_rfl)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => (originProbe.flow _).norm_bound (X s ω))

theorem deficit_int (ad : Adapted F X) (T s : ℝ≥0) :
    Integrable (deficit X T s) P :=
  (integrable_const _).sub (heat_test_int ad T s)

variable [F.IsComplete P] [F.IsRightContinuous] {p : Parameters}

theorem deficit_cost {ξ : Ω → FM} {L : ℕ}
    (h : Evolution p P F ξ X u) (hl : Resolve.Bounded ξ P L) (T : ℝ≥0) :
    ∀ s ≤ T, ∀ B, MeasurableSet[F s] B →
      (∫ ω in B, deficit X T T ω ∂P) ≤ ∫ ω in B, deficit X T s ω ∂P := by
  intro s hs B hb
  have ht : (T:ℝ) < (T:ℝ)+1/2 := by linarith
  have hi' := price_integrable h.paths p.ha p.hj p.hjq.le (h.uniform_moments hl) originProbe ht
  have eq := drift_balance h.tilt h.paths hi' hs ht hb
  have hi := heat_test_int (P := P) h.paths.adapted T
  unfold deficit
  rw [integral_sub (integrable_const _) (hi T).integrableOn,
    integral_sub (integrable_const _) (hi s).integrableOn,eq]
  exact sub_le_sub_left (le_add_of_nonneg_right
    (integral_nonneg fun _ => integral_nonneg fun _ => obs_nonneg ..)) _

end Unified.Local18
