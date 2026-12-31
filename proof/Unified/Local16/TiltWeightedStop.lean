import Unified.Local16.TiltWeighted

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

open Unified.BridgeScale Unified.Tail
variable {d : ℝ}

theorem JumpTilt.weighted_stop [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) (n : ℕ) :
    let H := fun ω s => c.weightedInput hd hT u s ω
    let r := c.levelTime d u n T
    let B := 15 * max 1 (C a)
    ∃ M N : ℝ≥0 → Ω → Space,
      Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Adapted F N ∧ (∀ ω, IsCadlag (fun t => N t ω)) ∧
      Vector.Converges (Q T) T
        (c.primitives D l u (marked (fun ω s => c.dampedInput T u s ω))) M ∧
      Vector.Converges (Q T) T (c.primitives D l u
        (marked (stoppedInput (fun ω => (r ω : WithTop ℝ≥0)) H))) N ∧
      (∀ᵐ ω ∂Q T, c.Damped hT.le μ u ω (M T ω) ∧
        ∀ t ≤ T, through (r ω) (Weighted.weight hd hT (M t ω)) = through (r ω) (N t ω)) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size N) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) *
            ∫⁻ ω, (Tail.clock a.val 0 (r ω) (c.weightedInput hd hT u) ω)^(q/a.val) ∂Q T := by
  intro H r B
  let τ := fun ω => (r ω : WithTop ℝ≥0)
  obtain ⟨hi,M,W,hA,hC,_,_,hM,hW,he⟩ := j.weighted_noise hs hd hT
  rw [(j.canonical hs).2] at hi hM hW he ⊢
  have hp : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2) :=
    c.weighted_pred hd hT hs.paths.predictable
  obtain ⟨N,ha,hb,hN,hh,hq⟩ := c.causal D j.cutoff hs.paths.predictable (fun p => (j.small p).1)
    (c.levelTime_stop d hs.paths.predictable n T) hp T hi hW
  refine ⟨M,N,hA,hC,ha,hb,hM,hN,?_,?_⟩
  · filter_upwards [he,hh] with ω hw hv
    refine ⟨hw.1,fun t ht => ?_⟩
    rw [← hw.2 t ht]
    exact hv.2 (r ω) le_rfl (through (r ω))
      (fun _ h _ y => c.through_weighted hd hT u h.le ω y) t ht
  · have ht (ω : Ω) : splitTime τ T ω = r ω := by
      apply WithTop.coe_eq_coe.mp
      rw [splitTime_coe,min_eq_left (WithTop.coe_le_coe.mpr (c.levelTime_le d u n T ω))]
    have hc (ω : Ω) : noiseClock a (stoppedInput τ H) T ω =
        Tail.clock a.val 0 (r ω) (c.weightedInput hd hT u) ω := by
      rw [clock_stop_eq,ht,noiseClock_eq]
    intro q hq₁ hq₂
    simp_rw [← hc]
    exact hq q hq₁ hq₂

end Unified.Local16.Control
