import Unified.DotTakeover.IndicatorShortTransfer
import Unified.DotTakeover.OccupationSharedReaders
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.IndicatorShort
open Unified.Laplace30
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel innerTest)
set_option maxHeartbeats 300000

/-- Uniformity is on precisely one compact support and one supremum
bound. A test-dependent prefactor or approximation error is not accepted
by this premise. -/
def UniformContinuousShort (Q : Terminal) (S : Set ℝ) (A v a C e : ℝ) : Prop :=
  ∀ f : ℝ→ℝ, Continuous f → HasCompactSupport f → Function.support f ⊆ S →
    Test f A → Unified.Hit27.ShortError Q f v a C e

theorem ball_short_of_uniform_continuous {Q : Terminal}
    (hp : ∀ μ, IsProbabilityMeasure (Q μ)) (x r : ℝ) {A : ℝ} (hA : 0≤A)
    {v a C e : ℝ} (h : UniformContinuousShort Q (Metric.closedBall x r) A v a C e) :
    Unified.Hit27.ShortError Q ((Metric.ball x r).indicator (fun _ : ℝ => A)) v a C e :=
  ball_short_of_uniform_ramps hp x r hA fun n =>
    h (ramp x r A n) (ramp_cont x r A n) (ramp_compact x r A n) (ramp_support x r A n) (ramp_test x r hA n)

theorem actual_ordinary_probability {α γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] (adm : RootAux.Admissible α γ)
    (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) (t : ℝ≥0) :
    ∀ μ, IsProbabilityMeasure (ordinaryRealizedKernel adm L B t μ) := by
  intro μ
  obtain ⟨X,z,hsol,hmap⟩ := ordinary_realized_kernel adm L B μ
  rw [← hmap]
  refine ⟨?_⟩
  rw [Measure.map_apply (Strong.path_equation hsol).2.1.adapted.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

/-- Projection for the exact original occupation first short-Laplace
test on the very same realized ordinary terminal law. -/
theorem actual_inner_short_of_uniform_continuous {α γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] (adm : RootAux.Admissible α γ)
    (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) (t : ℝ≥0) (x R : ℝ)
    {u b a C e : ℝ} (hu : 0<u)
    (h : UniformContinuousShort (ordinaryRealizedKernel adm L B t)
      (Metric.closedBall x (R*Real.sqrt u/4)) ((u^b)⁻¹) (t:ℝ) a C e) :
    Unified.Hit27.ShortError (ordinaryRealizedKernel adm L B t) (innerTest x R u b) (t:ℝ) a C e := by
  exact ball_short_of_uniform_continuous (actual_ordinary_probability adm L B t)
    x (R*Real.sqrt u/4) (inv_nonneg.mpr (Real.rpow_nonneg hu.le _)) h

/-- The original hit/oscillation second test has radius 3R sqrt(u)/4
and amplitude (u^b)^{-2}; no approximation error has been added. -/
theorem actual_outer_short_of_uniform_continuous {α γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] (adm : RootAux.Admissible α γ)
    (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) (t : ℝ≥0) (x R : ℝ)
    {u b a C e : ℝ}
    (h : UniformContinuousShort (ordinaryRealizedKernel adm L B t)
      (Metric.closedBall x (3/4*R*Real.sqrt u)) (((u^b)^2)⁻¹) (t:ℝ) a C e) :
    Unified.Hit27.ShortError (ordinaryRealizedKernel adm L B t) (Unified.Hit27.test x R u b) (t:ℝ) a C e := by
  exact ball_short_of_uniform_continuous (actual_ordinary_probability adm L B t)
    x (3/4*R*Real.sqrt u) (inv_nonneg.mpr (sq_nonneg (u^b))) h

end Unified.DotTakeover.IndicatorShort
#print axioms Unified.DotTakeover.IndicatorShort.ball_short_of_uniform_continuous
#print axioms Unified.DotTakeover.IndicatorShort.actual_ordinary_probability
#print axioms Unified.DotTakeover.IndicatorShort.actual_inner_short_of_uniform_continuous
#print axioms Unified.DotTakeover.IndicatorShort.actual_outer_short_of_uniform_continuous

