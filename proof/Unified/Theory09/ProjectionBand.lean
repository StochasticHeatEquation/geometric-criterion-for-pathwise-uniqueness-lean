import Unified.Theory09.BandMean
import Unified.ResolvePoisson

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

def bandTest (a : Index) (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ)
    (n : ℕ) := closedBand a θ (fun z => markField γ u f z.1 z.2) n

def projectionBase (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (θ : Ω → ℝ≥0)
    (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Gaussian.pair μ f + (1/2:ℝ) * ∫ s in Ioc (0:ℝ) ((min (θ ω) t : ℝ≥0):ℝ), Gaussian.drift X f ω s

def bandProjection (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  projectionBase μ X θ f t ω + D.value (bandTest a θ γ u f n) t ω

theorem bandTest_simple (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (hf : Gaussian.IsTest f) (n : ℕ) :
    SimpleWindow a F (bandTest a θ γ u f n) :=
  closedBand_simple (markField_predictable S.paths.predictable γ hf.1.continuous.measurable)
    hθ a n

/-- Projection identity for the original clipped exhaustion. The base
contains both the initial datum and the stopped physical heat integral. -/
theorem projected_product (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) (n : ℕ) :
    let U := bandTest a θ γ u f n
    let V := bandTest a θ γ u g n
    let B := fun e => projectionBase μ X θ e T
    let Y := fun e => bandProjection D μ X θ γ u e n T
    (∀ᵐ ω ∂P, Y f ω * Y g ω - Gaussian.pair μ f * Gaussian.pair μ g =
      (B f ω * B g ω - Gaussian.pair μ f * Gaussian.pair μ g) +
      B f ω * D.value V T ω + B g ω * D.value U T ω +
      (bandLeft D U V ω + bandLeft D V U ω) + D.value (fun z => U z * V z) T ω +
      bandDrift a U V ω) ∧
    Integrable (bandJump D U V) P ∧ Integrable (bandDrift a U V) P ∧
    (∫ ω, bandJump D U V ω ∂P) = ∫ ω, bandDrift a U V ω ∂P := by
  intro U V B Y
  have hu := bandTest_simple S hθ hf n
  have hv := bandTest_simple S hθ hg n
  have hU : cutOffAt T U := closedBand_cut ht _ _ _
  have hV : cutOffAt T V := closedBand_cut ht _ _ _
  obtain ⟨hj,he⟩ := band_jump_mean D hu hv hU
  refine ⟨?_,hj,(band_drift_integrable hu hv).1,he⟩
  filter_upwards [band_product D hu hv hU hV] with ω hω
  change (B f ω + D.value U T ω) * (B g ω + D.value V T ω) - _ = _
  rw [add_mul,mul_add,mul_add,hω]
  ring

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stopped_band_ucp {v : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : Compensated D v I) (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) :
    D.Converges (closedBand a θ v) (fun t ω => I (min (θ ω) t) ω) := by
  have hj := h.sub (h.after_stop hθ)
  have he : (I - (fun s ω => I s ω - I (min (θ ω) s) ω)) =
      (fun t ω => I (min (θ ω) t) ω) := by
    funext t ω
    simp
  rw [← he]
  exact (D.canonical_iff _ _).mpr hj.isIntegral

/-- No global clock and no second moment of the limiting integral. -/
theorem projection_ucp (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (hf : Gaussian.IsTest f) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |bandProjection D μ X θ γ u f n t ω -
      Gaussian.pair (X (min (θ ω) t) ω) f|}) atTop (𝓝 0) := by
  obtain ⟨_,I,hI,he⟩ := S.equation f hf
  have hu := stopped_band_ucp hI hθ T ε hε
  refine hu.congr' (.of_forall fun n => measure_congr ?_)
  filter_upwards [he] with ω hω
  change (∃ t ≤ T, ε < |D.value (bandTest a θ γ u f n) t ω - I (min (θ ω) t) ω|) ↔
    ∃ t ≤ T, ε < |bandProjection D μ X θ γ u f n t ω - Gaussian.pair (X (min (θ ω) t) ω) f|
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [(hω _).2.2.2,bandProjection,projectionBase,add_sub_add_left_eq_sub]

end Unified.Theory09
