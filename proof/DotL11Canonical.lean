import DotL11Signal

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian.WalshExp Unified.Stable Unified.BridgeScale

variable {H : ℝ≥0 → Ω → ℝ → ℝ} {B : ℝ≥0∞} {i : Stable.Index}

omit [IsProbabilityMeasure P] in
theorem square_of_clock (hfin : B ≠ ∞)
    (h : ∀ t ω, Tail.clock 2 0 t H ω ≤ B) : LocallySquareIntegrable P H := by
  intro t
  filter_upwards with ω
  have hb : pathEnergy H t ω ≤ B := by
    simpa only [pathEnergy,spatialEnergy,Tail.clock,NNReal.coe_zero,eNorm_pow,ENNReal.rpow_two]
      using h t ω
  exact ne_top_of_le_ne_top hfin hb

/-- Deterministic clock control makes the additional Gaussian cap invisible. -/
theorem white_log (W : WhiteNoise P F) (hp : PredictableField F H)
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock 2 0 t H ω ≤ B) :
    DriverLog (.white W) (logValue W hp (square_of_clock hfin h)) := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hfin
  refine ⟨H,hp,square_of_clock hfin h,k,?_⟩
  funext t ω
  have ht : (t:WithTop ℝ≥0) ≤ energyStop H k ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨u,_,hu⟩
    have hb : pathEnergy H u ω ≤ B := by
      simpa only [pathEnergy,spatialEnergy,Tail.clock,NNReal.coe_zero,eNorm_pow,ENNReal.rpow_two]
        using h u ω
    exact hk.not_ge (hu.le.trans hb)
  exact (stoppedProcess_eq_of_le (u:=logValue W hp (square_of_clock hfin h)) ht).symm

def marks (H : ℝ≥0 → Ω → ℝ → ℝ) := Unified.Local16.driver (fun ω t y => H t ω y)

omit [F.IsRightContinuous] in
theorem marks_pred (hp : PredictableField F H) : MarkedPredictable F (marks H) :=
  Unified.Stable.predictable_lift (H:=fun ω t y => H t ω y) hp

omit [F.IsRightContinuous] in
theorem marks_clock (hp : PredictableField F H)
    (i : Stable.Index) (t : ℝ≥0) (ω : Ω) :
    spent i (marks H) ω t = C i * Tail.clock i.val 0 t H ω := by
  rw [← amplitudeClock_eq i H 0 t ω]
  exact spent_amplitude (H:=fun ω t y => H t ω y) i ω t
    ((marks_pred hp).measurable.comp measurable_prodMk_left)

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem marks_cost (hp : PredictableField F H)
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock i.val 0 t H ω ≤ B) :
    LocalCost i P (marks H) := by
  intro t
  filter_upwards with ω
  rw [marks_clock hp]
  exact ENNReal.mul_lt_top (C_lt_top i) ((h t ω).trans_lt (lt_top_iff_ne_top.mpr hfin))

def markedLog (J : MarkedPRM i P F) (hp : PredictableField F H)
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock i.val 0 t H ω ≤ B) (t : ℝ≥0) (ω : Ω) :=
  -J.integral (marks_cost hp hfin h) (marks_pred hp) t ω -
    Unified.Stable.Laplace.area i (marks H) t ω

theorem marked_log (J : MarkedPRM i P F) (hp : PredictableField F H)
    (hn : ∀ t ω y, 0 ≤ H t ω y)
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock i.val 0 t H ω ≤ B) :
    DriverLog (.marked J) (markedLog J hp hfin h) := by
  have hc : LocalCost i P (marks H) := marks_cost hp hfin h
  have hm := marks_pred hp
  refine ⟨marks H,J.integral hc hm,(J.integral_spec hc hm).compensated hm hc,
    fun z => mul_nonneg (hn _ _ _) (le_max_right ..),?_,rfl⟩
  intro t
  refine ⟨C i * B,ENNReal.mul_ne_top (C_lt_top i).ne hfin,?_⟩
  filter_upwards with ω
  rw [marks_clock hp]
  exact mul_le_mul_right (h t ω) _

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
