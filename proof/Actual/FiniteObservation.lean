import Actual.SliceIdentity
import Actual.JointInput
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

theorem eval_field (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Measurable (fun z : ℝ≥0 × ℝ => v z.1 ω z.2) :=
  (predictable_measurable F hv).comp
    (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop)

theorem field_at {u : ℝ≥0 × ℝ → ℝ≥0} (h : Measurable u) (t : ℝ≥0) :
    Measurable (fun x => u (t,x)) := h.comp (measurable_const.prodMk measurable_id)

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg

/-- The pre-addition field is evaluated on the original observed points.
The extra measure consists exactly of updates with time equal to t. -/
def observation (t : ℝ≥0) (ω : Ω) : FiniteMeasure ℝ :=
  post (vₖ t ω) (Driven.observed D L ω) (marked b γ k vₖ ω) t

theorem finite_identity [F.IsComplete P] :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      (observation D L μ b hk hg t ω).toMeasure = Paths.densityMeasure (vₖ t ω) +
        jumpMass (Driven.observed D L ω) (marked b γ k vₖ ω) t ∧
      ∀ f g : ℝ →ᵇ ℝ, Probe f g →
      (∫ x, f x ∂observation D L μ b hk hg t ω) =
        (∫ x, HeatStart.evolve μ (1/(k:ℝ)) x * f x) +
        1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, (vₖ s.toNNReal ω x:ℝ) * g x) +
        pre D L b γ vₖ (block 0 t f) ω := by
  unfold observation Driven.observed
  have hv := stage_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  have H := stage_mild D L μ b hk hg
  unfold StageMild Driven.observed at H
  filter_upwards [hi,(boxes D L).1,sparse_history D L,H]
    with ω hw hν hs he t ht
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=vₖ) b γ k ω hm
  let I := initial μ hk
  let N := source hmark (hj t).1
  let B := source hmark (hj t).2
  have hp (z) : 0 ≤ marked b γ k vₖ ω z :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  have hx : (fun x => (vₖ t ω x:ℝ)) =ᵐ[volume] superpose I N B t := by
    filter_upwards with x
    rw [superpose,initial_heat _ _ (NNReal.coe_pos.mpr ht),
      source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_stage D L μ b hk hg hν (hs t) ht x
  have hr : ∀ᵐ r ∂volume.restrict (Ioc 0 (t:ℝ)),
      (fun x => (vₖ r.toNNReal ω x : ℝ)) =ᵐ[volume] superpose I N B r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he,
      ae_restrict_mem measurableSet_Ioc] with r hr hr'
    filter_upwards [hr] with x hx
    rw [superpose,initial_heat _ _ hr'.1,source_heat _ _ hr'.2,source_heat _ _ hr'.2,hx]
  obtain ⟨he',hy⟩ := slice_combine (u:=vₖ t ω) (μ:=μ) hk ht
    (field_at hm t) hmark hp
    (hj t).1 (hj t).2 (no_rate_atom L t) hx
  constructor
  · exact he'
  intro f g h
  rw [hy f]
  have h' := combine_eq (μ:=μ) (p:=fun r x => (vₖ r.toNNReal ω x : ℝ)) hk ht hmark (hj t).1 (hj t).2 hr h
  simp only [finiteAt,Real.toNNReal_coe] at h'
  exact h'

end SHEClosed.Actual.Slice
