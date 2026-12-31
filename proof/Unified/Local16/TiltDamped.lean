import Unified.Local16.HeatDamped
import Unified.Local16.TiltMapNoise

/-! The discounted mild formula, retaining the original filtration and
one terminal law for both Hilbert limits. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

theorem JumpTilt.damped_mild [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hT : (T:ℝ) ≤ 1) :
    ∃ L M : ℝ≥0 → Ω → Space,
      Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked (heatInput T c.γ u))) L ∧
      Vector.Converges (Q T) T
        (c.primitives D l u (marked (fun ω s => c.dampedInput T u s ω))) M ∧
      ∀ᵐ ω ∂Q T,
        Conv.Represents T μ u (fun t w => L t w + c.heatDrift T u t w) ω ∧
        (∀ t ≤ T, M t ω = transport hT c.rate_nn (L t ω)) ∧ c.Damped hT μ u ω (M T ω) := by
  obtain ⟨_,L,_,_,ha,hb,_,_,hL,_,he,_⟩ := j.mild hs T (isStoppingTime_const F T)
  obtain ⟨M,hA,hB,hM,hR⟩ := j.map_noise hs Conv.basis (integrand_pred hs.paths.predictable T c.γ)
    (transport hT c.rate_nn) (c.transport_input hT u) (stable_clock hs T)
    (c.markBias_integrable j.cutoff hs.paths.predictable T T) hL
  refine ⟨L,M,ha,hb,hA,hB,hL,hM,?_⟩
  filter_upwards [he,hR] with ω hw hω
  refine ⟨hw.2.1,hω,?_⟩
  rw [hω T le_rfl]
  exact c.damped_of_rep j.cutoff hs.paths.predictable hT hw.2.1

end Unified.Local16.Control
