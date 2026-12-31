import Actual.StageTest
import Actual.EndpointMean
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
attribute [local instance] measure_borel measure_countable
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg
variable [F.IsComplete P]
local notation "Xₖ" => finitePath D L μ b hk hg

theorem finite_expectation (h : Admissible a γ) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Integrable (fun ω => ∫ x, f x ∂Xₖ t ω) P ∧
    (∫ ω, ∫ x, f x ∂Xₖ t ω ∂P) =
      ∫ x, f x ∂spread μ (by positivity : 0 < (t:ℝ)+1/(k:ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hv := stage_pred D L μ b hk hg
  have he := (stage_trace D L μ b hk hg).mono fun _ hw => hw t f
  rw [pre_eq D L b γ (end_good true t f) (end_within hn f) hv] at he
  obtain ⟨hi,hz⟩ := simple_mean D
    (active_window L b h (end_good true t f) (end_within hn f) hv) n
  refine ⟨((integrable_const _).add hi).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae (show _ =ᵐ[P] _ from he),MeasureTheory.integral_add
    (integrable_const _) hi,integral_const,probReal_univ,one_smul,hz,add_zero,spread_test]

omit [IsProbabilityMeasure P] [F.IsComplete P] in
theorem identify_mean {Y : Ω → FiniteMeasure ℝ} {ρ : FiniteMeasure ℝ}
    (hm : Measurable Y) (he : ∀ f : ℝ →ᵇ ℝ,
      Integrable (fun ω => ∫ x, f x ∂Y ω) P ∧ (∫ ω, ∫ x, f x ∂Y ω ∂P) = ∫ x, f x ∂ρ) :
    P.bind (fun ω => (Y ω).toMeasure) = ρ.toMeasure := by
  have hY : Measurable (fun ω => (Y ω).toMeasure) := measurable_subtypeVal.comp hm
  symm
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let g : ℝ →ᵇ ℝ := ⟨⟨fun x => (f x).toReal,NNReal.continuous_coe.comp f.continuous⟩,f.map_bounded'⟩
  have hp (x) : 0 ≤ g x := (f x).val_nonneg
  have hc (M : FiniteMeasure ℝ) :
      (∫⁻ x, (f x:ℝ≥0∞) ∂M) = ENNReal.ofReal (∫ x, g x ∂M) := by
    rw [ofReal_integral_eq_lintegral_ofReal (g.integrable _) (ae_of_all _ hp)]
    exact lintegral_congr fun x => ENNReal.ofReal_coe_nnreal.symm
  rw [Measure.lintegral_bind hY.aemeasurable f.measurable_coe_ennreal_comp.aemeasurable,
    hc,← (he g).2,ofReal_integral_eq_lintegral_ofReal (he g).1
      (ae_of_all _ fun _ => integral_nonneg hp)]
  exact lintegral_congr fun _ => (hc _).symm

theorem stage_mean_measure (h : Admissible a γ) (t : ℝ≥0) :
    P.bind (fun ω => (Xₖ t ω).toMeasure) =
      (spread μ (by positivity : 0 < (t:ℝ)+1/(k:ℝ))).toMeasure :=
  identify_mean ((stage_adapted D L μ b hk hg h t).mono (F.le _) le_rfl)
    (finite_expectation D L μ b hk hg h t)

theorem stage_mean_set (h : Admissible a γ) (t : ℝ≥0) {C : Set ℝ} (hC : MeasurableSet C) :
    (∫⁻ ω, (Xₖ t ω).toMeasure C ∂P) =
      ∫⁻ x in C, ENNReal.ofReal (HeatStart.evolve μ (t+1/(k:ℝ)) x) := by
  have hm : Measurable (fun ω => (Xₖ t ω).toMeasure) :=
    measurable_subtypeVal.comp ((stage_adapted D L μ b hk hg h t).mono (F.le _) le_rfl)
  rw [← Measure.bind_apply hC hm.aemeasurable,stage_mean_measure D L μ b hk hg h t]
  change (volume.withDensity (fun x => ((HeatStart.evolve μ (t+1/(k:ℝ)) x).toNNReal:ℝ≥0∞))) C = _
  rw [withDensity_apply _ hC]
  exact lintegral_congr fun x => rfl

end SHEClosed.Actual.Slice
