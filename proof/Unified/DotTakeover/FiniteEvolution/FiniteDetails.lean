import Unified.DotTakeover.FiniteEvolution.FiniteInnerFast
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 400000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight Slice
attribute [local irreducible] stage X deterministic finiteRead marked finitePath
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {k : ℕ} {a γ : ℝ} {δ : Index}
variable [IsProbabilityMeasure P] [F.IsComplete P]
  (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
  (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "uₖ" => stage D L μ b hk hg
local notation "Yₖ" => finitePath D L μ b hk hg

omit μ in
theorem stage_order_all :
    ∀ᵐ ω ∂P, ∀ μ ν : FiniteMeasure ℝ, μ.toMeasure ≤ ν.toMeasure →
      ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ,
        stage D L μ b hk hg t ω x ≤ stage D L ν b hk hg t ω x := by
  filter_upwards [(boxes D L).1,sparse_history D L] with ω hN hs
  intro μ ν hm t ht x
  let p := recipe L b hk hg
  have hd : 0 < 1/(k:ℝ) := by positivity
  rw [← NNReal.coe_le_coe]
  rw [stage, stage, generated_at D L p μ hd hN (hs t) ht le_rfl,
    generated_at D L p ν hd hN (hs t) ht le_rfl]
  exact field_order p hm hd (hs t) (NNReal.coe_pos.mpr ht) x

theorem stage_weak_density :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ f g : ℝ →ᵇ ℝ, Probe f g →
      (∫ x, f x ∂Yₖ t ω) =
        (∫ x, f x ∂Yₖ 0 ω) +
        1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, (uₖ s.toNNReal ω x:ℝ) * g x) +
        pre D L b γ uₖ (block 0 t f) ω := by
  filter_upwards [finite_identity D L μ b hk hg] with ω hw t f g hP
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    simp [pre,finiteNoise,finiteRead,block]
  rw [at_positive D L μ b hk hg ht,at_zero,spread_test]
  exact (hw t ht).2 f g hP

variable (had : Admissible a γ)

theorem stage_mean_real (T : ℕ) :
    let u := stage D L μ b hk had.range
    ∀ᵐ z ∂Clock.spaceTime T,
      Integrable (fun ω => (u z.1.toNNReal ω z.2 : ℝ)) P ∧
      (∫ ω, (u z.1.toNNReal ω z.2 : ℝ) ∂P) =
        HeatStart.evolve μ (z.1+1/(k:ℝ)) z.2 := by
  intro u
  have hv := stage_pred D L μ b hk had.range
  filter_upwards [stage_mean D L μ b hk had T,strip_ae T] with z he ht
  have hm : Measurable fun ω => (u z.1.toNNReal ω z.2 : ℝ) :=
    (NNReal.continuous_coe.measurable.comp (SHEClosed.Weighted.field_measurable F hv)).comp
      (show Measurable (fun ω : Ω => (ω,z)) by fun_prop)
  have hp : ∀ ω, 0 ≤ (u z.1.toNNReal ω z.2 : ℝ) := fun _ => NNReal.coe_nonneg _
  rw [← heat_eq μ (add_pos ht.1 (by positivity : 0 < 1/(k:ℝ)))] at he
  change (∫⁻ ω, ENNReal.ofReal (u z.1.toNNReal ω z.2 : ℝ) ∂P) = _ at he
  have hi : Integrable (fun ω => (u z.1.toNNReal ω z.2 : ℝ)) P :=
    ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)] at he
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp) (HeatStart.nonneg _ _ _)).mp he⟩

#print axioms stage_order_all
#print axioms stage_weak_density
#print axioms stage_mean_real
end SHEClosed.Actual.Takeover
