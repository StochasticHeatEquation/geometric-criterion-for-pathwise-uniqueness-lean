import DotL11Canonical
import Unified.Local16.DriverArea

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
open Unified.Gaussian.WalshExp Unified.Stable

variable {H : ℝ≥0 → Ω → ℝ → ℝ} {B : ℝ≥0∞} {i : Stable.Index}

omit [F.IsRightContinuous] in
theorem raw_signal_meas (hp : PredictableField F H) (ω : Ω) :
    Measurable (fun p : Point => H p.1 ω p.2.1 * p.2.2) := by
  have hm := Measurable.mono hp (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hh : Measurable (fun p : Point => ((p.1,ω),p.2.1)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd.fst
  exact (hm.comp hh).mul measurable_snd.snd

theorem marks_area (J : MarkedPRM i P F) (hp : PredictableField F H)
    (hn : ∀ t ω y, 0 ≤ H t ω y) (hfin : B ≠ ∞)
    (h : ∀ t ω, Tail.clock i.val 0 t H ω ≤ B) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Unified.Stable.Laplace.area i (marks H) t ω =
      (Tail.clock i.val 0 t H ω).toReal := by
  have hc : LocalCost i P (marks H) := marks_cost hp hfin h
  have hm := marks_pred hp
  have hi := (J.integral_spec hc hm).compensated hm hc
  have hi' : Compensated J (fun z => (1:ℝ) * Unified.Local16.driver
      (fun ω t y => H t ω y) z) (J.integral hc hm) := by
    simp only [one_mul]
    exact hi
  have ha := Unified.Local16.driver_area zero_le_one
    (fun ω t y => hn t ω y) (raw_signal_meas hp) hi' t
  simpa only [one_mul,Real.one_rpow,marks,amplitudeClock_eq] using ha

/-- The scalar path observation plus a linear deterministic drift. -/
def WeakRead (P : Measure Ω) (r : Regularization α) (γ K e R δ : ℝ)
    (T : ℝ≥0) (μ : Unified.Laplace30.State) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s ∈ Icc δ ((T:ℝ)+δ), ∀ᵐ ω ∂P,
    let t := clock ((T:ℝ)+δ) s
    level K e R δ T X a n t ω = start K e R δ T μ + I t ω -
      (primitive ((T:ℝ)+δ) (price r γ K e R δ T a n) s ω -
        (Tail.clock α 0 t (signal r γ K e R δ T a n) ω).toReal)

theorem white_read {r : Regularization 2}
    (W : WhiteNoise P F) (n : ℕ)
    (hp : PredictableField F (signal r γ K e R δ T a n))
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock 2 0 t (signal r γ K e R δ T a n) ω ≤ B)
    (hw : WeakRead P r γ K e R δ T μ X a n
      (fun t ω => Real.sqrt 2 * localIntegral W hp (square_of_clock hfin h) t ω)) :
    ∃ L, DriverLog (.white W) L ∧ LogRead P r γ K e R δ T μ X a n L := by
  refine ⟨_,white_log W hp hfin h,?_⟩
  intro s hs
  filter_upwards [hw s hs] with ω hx
  dsimp only at hx
  rw [hx,logValue]
  simp only [pathEnergy,spatialEnergy,Tail.clock,NNReal.coe_zero,eNorm_pow,ENNReal.rpow_two]
  ring

theorem marked_read {r : Regularization i.val}
    (J : MarkedPRM i P F) (n : ℕ)
    (hp : PredictableField F (signal r γ K e R δ T a n))
    (hn : ∀ t ω y, 0 ≤ signal r γ K e R δ T a n t ω y)
    (hfin : B ≠ ∞) (h : ∀ t ω, Tail.clock i.val 0 t (signal r γ K e R δ T a n) ω ≤ B)
    (hw : WeakRead P r γ K e R δ T μ X a n
      (J.integral (marks_cost hp hfin h) (marks_pred hp))) :
    ∃ L, DriverLog (.marked J) L ∧ LogRead P r γ K e R δ T μ X a n L := by
  refine ⟨_,marked_log J hp hn hfin h,?_⟩
  intro s hs
  filter_upwards [hw s hs,marks_area J hp hn hfin h (clock ((T:ℝ)+δ) s)] with ω hx hy
  dsimp only at hx
  rw [hx,markedLog,hy]
  ring

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
