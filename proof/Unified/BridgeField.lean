import Unified.BridgeScale
import Unified.StableEquation

/-! The exact stable integrability criterion for signed predictable amplitudes,
and its application to the tested noise of a solution. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
open Unified.Clock Unified.BridgeScale
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {γ : ℝ}

theorem markField_predictable (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    MarkedPredictable F (fun p => markField γ u f p.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hv := hm.comp (measurable_fst.prodMk hx)
  exact ((hf.comp hx).mul ((NNReal.continuous_coe.measurable.comp hv).pow_const γ)).mul
    ((measurable_snd.comp measurable_snd).max measurable_const)

variable {H : Ω → ℝ≥0 → ℝ → ℝ}

omit m in
theorem spent_amplitude (a : Index) (ω : Ω) (T : ℝ≥0)
    (hm : Measurable (fun p : Point => H ω p.1 p.2.1 * max p.2.2 0)) :
    spent a (fun p => H p.1 p.2.1 p.2.2.1 * max p.2.2.2 0) ω T =
      C a * ∫⁻ s in Ioc 0 T, ∫⁻ y, ‖H ω s y‖ₑ ^ a.val
        ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal) := by
  have ht : {p : Point | p.1 ≤ T} =ᵐ[intensity a] Ioc 0 T ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [hpos]
  have hc := cost_cont.measurable.comp hm
  erw [spent, Measure.restrict_congr_set ht, intensity, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ hc.aemeasurable,
    ← lintegral_const_mul' _ _ (C_lt_top a).ne]
  apply lintegral_congr
  intro s
  erw [lintegral_prod _ (hc.comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ (C_lt_top a).ne]
  exact lintegral_congr fun y => cost_scale a (H ω s y)

theorem localCost_iff_amplitude (a : Index)
    (hm : ∀ ω, Measurable (fun p : Point => H ω p.1 p.2.1 * max p.2.2 0)) :
    LocalCost a P (fun p => H p.1 p.2.1 p.2.2.1 * max p.2.2.2 0) ↔
      ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖H ω s y‖ₑ ^ a.val
        ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal)) < ∞ := by
  apply forall_congr'
  intro T
  apply eventually_congr
  filter_upwards with ω
  rw [spent_amplitude a ω T (hm ω), ENNReal.mul_lt_top_iff]
  simp only [C_lt_top, true_and, (C_pos a).ne', false_or]
  exact or_iff_left_of_imp (fun hz => hz.trans_lt ENNReal.zero_lt_top)

theorem localCost_of_clock (hu : Paths.PredictableField F.predictable u)
    (hγ : 0 ≤ γ) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞) :
    LocalCost a P (fun p => markField γ u f p.1 p.2) := by
  apply (localCost_iff_amplitude (H := fun ω s y => f y * (u s ω y : ℝ)^γ)
    a (markField_measurable hu γ hf)).mpr
  intro T
  filter_upwards [hc] with ω hw
  have ha := (zero_lt_one.trans a.property.1).le
  have hB := ENNReal.rpow_lt_top_of_nonneg ha (ENNReal.ofReal_ne_top (r := B))
  have hfin := ENNReal.mul_lt_top hB (hw T)
  rw [spaceTime, lintegral_prod _ (measurable_power hu _ ω).aemeasurable,
    time_comap, ← lintegral_const_mul' _ _ hB.ne] at hfin
  refine lt_of_le_of_lt (lintegral_mono ?_) hfin
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hB.ne]
  apply lintegral_mono
  intro y
  simp only [power, Real.toNNReal_coe, Real.eNorm_eq_ofReal_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hγ,
    ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _ ha,
    ← ENNReal.rpow_mul,mul_comm γ a.val]
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (by simpa [Real.norm_eq_abs] using hb y)) ha) zero_le

theorem Solution.localCost [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {D : MarkedPRM a P F}
    (h : Solution D γ μ X u) {f : ℝ → ℝ} (hf : Gaussian.IsTest f) :
    LocalCost a P (fun p => markField γ u f p.1 p.2) := by
  obtain ⟨_,hb⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact localCost_of_clock h.paths.predictable
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1)
    hf.1.continuous.measurable hb h.global_clock

end Unified.Stable
#print axioms Unified.Stable.markField_predictable
#print axioms Unified.Stable.spent_amplitude
#print axioms Unified.Stable.localCost_iff_amplitude
#print axioms Unified.Stable.localCost_of_clock
#print axioms Unified.Stable.Solution.localCost
