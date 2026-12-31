import Unified.Local16.TiltHilbert
import Unified.Local16.HeatBias
import Unified.ConvMild

/-! 4fc7a0a2 v2 short-spatial-control-proof, lines 36–39.
The original PRM and its terminal density are unchanged throughout. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Unified.Tail Unified.BridgeScale

theorem JumpTilt.heat_identity [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    {J L : ℝ≥0 → Ω → Space}
    (hJ : Tail.Jump Conv.basis D (Conv.integrand T c.γ u) 0 T univ J)
    (hL : Vector.Converges (Q T) T (c.primitives D l u (marked (heatInput T c.γ u))) L) :
    ∀ᵐ ω ∂Q T, ∀ t ≤ T, J t ω = L t ω + c.heatDrift T u t ω := by
  have he := j.hilbert_identity hs (integrand_pred hs.paths.predictable T c.γ) hJ
    (c.markBias_integrable j.cutoff hs.paths.predictable T T) hL
  filter_upwards [he] with ω hw t ht
  rw [hw t ht,← (c.heatDrift_formula j.cutoff hs.paths.predictable T t ω).2]
  rfl

theorem JumpTilt.mild [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    let H := heatInput T c.γ u
    let A := fun ω => noiseClock a H (splitTime τ T ω) ω
    let B := 15 * max 1 (C a)
    ∃ J L M : ℝ≥0 → Ω → Space,
      Tail.Jump Conv.basis D (Conv.integrand T c.γ u) 0 T univ J ∧
      Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked H)) L ∧
      Vector.Converges (Q T) T (c.primitives D l u (marked (stoppedInput τ H))) M ∧
      (∀ᵐ ω ∂Q T, (∀ t ≤ T, J t ω = L t ω + c.heatDrift T u t ω) ∧
        Conv.Represents T μ u (fun t w => L t w + c.heatDrift T u t w) ω ∧
        (∀ t ≤ splitTime τ T ω, L t ω = M t ω) ∧
        ∀ t ≤ T, through (splitTime τ T ω) (L t ω) = through (splitTime τ T ω) (M t ω)) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size M) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q T := by
  intro H A B
  obtain ⟨J,hJ,hrep⟩ := Conv.stable_mild hs T
  obtain ⟨L,M,ha,hc,ha',hc',hL,hM,he,hq⟩ := j.stopped_heat hs T hτ
  refine ⟨J,L,M,hJ,ha,hc,ha',hc',hL,hM,?_,hq⟩
  filter_upwards [(j.equivalent T _).mpr hrep,j.heat_identity hs hJ hL,he] with ω hr hi hw
  refine ⟨hi,?_,hw⟩
  unfold Conv.Represents at hr ⊢
  rw [hi T le_rfl] at hr
  exact hr

end Unified.Local16.Control
