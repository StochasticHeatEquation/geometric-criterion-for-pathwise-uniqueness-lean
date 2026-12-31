import Unified.Theory09.DensityRate
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Unnormalized, fixed-lag quadratic heat test. The explicitly measurable
left-density integrand is identified with the physical pre-state expression
on the common stopped time measure. No mollifier appears in the inputs. -/
theorem gaussian_sharp_stopped (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (hm : 0 < n) (T t : ℝ≥0) (hh : a ≤ h)
    (k x : ℝ) (hc : 0 < c) (hl : 0 ≤ l) :
    let σ := shapeStop X u a (2*γ) n T t
    let G := sharpHeat h k x c l
    let L := densityDrift u γ h k x c l
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), L (ω,s)
    Measurable L ∧ shapeDrift X u γ h k x c l =ᵐ[stopped P σ] L ∧
    Integrable (finalPair X σ t G) P ∧ Integrable L (stopped P σ) ∧ Integrable I P ∧
    (∫ ω, finalPair X σ t G ω ∂P) - squarePair G μ = ∫ ω, I ω ∂P := by
  intro σ G L I
  -- Same choice as Theory08.CuspHeat.moll_exists at 41086760d.
  let b : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hs (r : ℝ) (hr : 1 ≤ |r|) : b.normed volume r = 0 := by
    by_contra h
    have he : r ∈ Function.support (b.normed volume) := h
    rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact hr.not_gt he
  obtain ⟨hY,hR,_,he⟩ := sharp_window_rule S ha hm T t hh k x hc hl
    b.continuous_normed b.hasCompactSupport_normed b.nonneg_normed b.integral_normed hs
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hp := ha.trans_le hh
  have hu := densityDrift_ae S.paths σ hp γ k x c hl
  have hL : Integrable L (stopped P σ) := hR.congr hu
  obtain ⟨hI,hi⟩ := stopped_fubini hσ ht hL
  exact ⟨densityDrift_meas S.paths.predictable hp γ k x c l,hu,hY,hL,hI,
    he.trans ((stopped_fubini hσ ht hR).2.trans ((integral_congr_ae hu).trans hi.symm))⟩

end Unified.Theory09
