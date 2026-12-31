import Unified.Laplace30.ShortFamily
import Unified.Hit27.HitLaplace27
import Unified.DotTakeover.WindowBackward05
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

theorem power_eq (α γ : ℝ) : powerIndex α γ + 1/2 = massPower α γ := by
  unfold massPower Window05.k SHEClosed.Joint.scaling powerIndex
  ring

/-- Definitionally the expanded UniformContinuousShort premise of
IndicatorShortActual, with actual Hit27.ShortError and all starts. -/
def continuousOnBall (Q : Terminal) (u b R t a C e : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Function.support f ⊆ Metric.closedBall 0 (2+3/4*R*Real.sqrt u) →
    Test f (((u^b)^2)⁻¹) → Hit27.ShortError Q f t a C e

theorem supported_zero {f : ℝ → ℝ} {B x : ℝ}
    (h : Function.support f ⊆ Metric.closedBall 0 B) (hx : B < |x|) : f x = 0 := by
  by_contra he
  have hh := h (show x ∈ Function.support f from he)
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hh
  exact hx.not_ge hh

/-- No continuity in the bound, no restriction on the mass. -/
def common (Q : Terminal) (u b R t a C e : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Function.support f ⊆ Metric.closedBall 0 (2+3/4*R*Real.sqrt u) →
    Test f (((u^b)^2)⁻¹) → Hit27.ShortError Q f t a C e

theorem to_continuous {Q : Terminal} {u b R t a C e : ℝ}
    (h : common Q u b R t a C e) : continuousOnBall Q u b R t a C e :=
  fun f _ _ hs ht => h f hs ht

theorem common_of_box {u b R C e : ℝ} {K : Terminal} {T : ℝ≥0}
    (h : ∀ f : ℝ → ℝ, Test f (((u^b)^2)⁻¹) →
      (∀ x : ℝ, 2+3/4*R*Real.sqrt u < |x| → f x = 0) →
      ∀ μ ν : State, 0 ≤ delta K f μ ν ∧ delta K f μ ν ≤ value K f μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + e)) :
    common K u b R T (massPower α γ) C e := by
  rw [power_eq] at h
  exact fun f hs ht μ ν => (h f ht (fun _ hx => supported_zero hs hx) μ ν).2

end Unified.Laplace30.ShortTransfer
