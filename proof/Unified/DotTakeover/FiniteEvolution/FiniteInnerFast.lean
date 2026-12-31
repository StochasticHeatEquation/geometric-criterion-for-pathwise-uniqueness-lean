import Unified.DotTakeover.FiniteEvolution.FiniteReadBound
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
set_option maxHeartbeats 400000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight
attribute [local irreducible] stage X deterministic finiteRead marked
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {k : ℕ} {a γ : ℝ} {δ : Index}
variable [IsProbabilityMeasure P] [F.IsComplete P]
  (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
  (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "uₖ" => stage D L μ b hk hg

-- The common pathwise event must precede all w, to permit testing by the
-- actual realized Hilbert vector itself (not a fixed probe).
theorem stage_inner_all (T : ℕ) :
    ∀ᵐ ω ∂P, ∀ w : H T,
      ⟪w,X T uₖ ω - deterministic T μ hk⟫ =
      finiteRead (observed D L ω) (marked b γ k uₖ ω) (test w) -
      finiteRead (select L (intensity δ)) (marked b γ k uₖ ω) (test w) := by
  have hv : Paths.PredictableField F.predictable uₖ := stage_pred D L μ b hk hg
  have hrep := stage_rep D L μ b hk hg
  obtain ⟨hN,hν⟩ := boxes D L
  obtain ⟨hfin,hi⟩ := finite_on_boxes b hg.1 hg.2 hv hN hν 1
  filter_upwards [hi,hN,sparse_history D L,X_ae T hv hrep] with ω hw hN' hs hX
  obtain ⟨hN'',hi'⟩ := hw
  have hm : Measurable (marked b γ k uₖ ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hv).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  have he : ∀ᵐ z ∂Clock.spaceTime T,
      X T uₖ ω z = deterministic T μ hk z +
        shot (observed D L ω) (marked b γ k uₖ ω) z.1 z.2 -
        shot (select L (intensity δ)) (marked b γ k uₖ ω) z.1 z.2 := by
    filter_upwards [hX,deterministic_ae T μ hk,strip_ae T] with z hz hd hT
    have hi0 := pointwise_stage D L μ b hk hg hN' (hs z.1.toNNReal)
      (Real.toNNReal_pos.mpr hT.1) z.2
    simp only [Real.coe_toNNReal _ hT.1.le] at hi0
    rw [hz,hd]
    exact hi0
  intro w
  exact pair_of_shots hm (hi' T).1 (hi' T).2 w (X T uₖ ω) (deterministic T μ hk) he

#print axioms stage_inner_all
end SHEClosed.Actual.Takeover
