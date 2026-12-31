import Version13
import Unified.MildDensity
import Unified.GaussianClock
import Unified.ConvMild
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

theorem raw_en (hu : Unified.Paths.PredictableField F.predictable u)
    (_hj : 0 ≤ j) {o : Ω} (h : acc u j o T < ∞) :
    Integrable (en u j o) (Unified.Clock.spaceTime T) := by
  have e : en u j o = fun p => (Unified.Clock.power u j o p).toReal := by
    funext p
    unfold en field Unified.Clock.power
    rw [← ENNReal.toReal_rpow,ENNReal.coe_toReal]
  rw [e]
  exact integrable_toReal_of_lintegral_ne_top
    (Unified.Clock.measurable_power hu _ o).aemeasurable h.ne

variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]

theorem square_en {o : Ω}
    (h : MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal o p.2 : ℝ)) 2 (Unified.Clock.spaceTime T)) :
    Integrable (en u 2 o) (Unified.Clock.spaceTime T) := by
  unfold en field
  simpa only [Real.rpow_two] using h.integrable_sq

theorem gaussian_version {W : WhiteNoise μ F} (S : Unified.Gaussian.Solution W γ ν X u)
    (ha : 0 < a) (T : ℝ≥0) :
    ∃ D : PathData Ω, IsSFiniteKernel D.m ∧ D.T = T ∧
      ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a (2*γ) T o := by
  have hj : 0 ≤ 2*γ := by linarith [S.admissible.1]
  exact version S.paths ha hj ((S.clock T).mono fun _ ho =>
    raw_en S.paths.predictable hj ho)
    ((Unified.Conv.gaussian_l2 S).mono fun o ho => square_en (ho T))

theorem stable_version {b : Unified.Stable.Index} {N : Unified.Stable.MarkedPRM b μ F}
    (S : Unified.Stable.LocalSolution N γ ν X u)
    (ha : 0 < a) (T : ℝ≥0) :
    ∃ D : PathData Ω, IsSFiniteKernel D.m ∧ D.T = T ∧
      ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a (b.val*γ) T o := by
  have hb : 0 < b.val := zero_lt_one.trans b.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) S.admissible.1
  have hj : 0 ≤ b.val*γ := by positivity
  exact version S.paths ha hj (S.global_clock.mono fun _ ho =>
    raw_en S.paths.predictable hj (ho T))
    ((Unified.Conv.stable_l2 S).mono fun o ho => square_en (ho T))
