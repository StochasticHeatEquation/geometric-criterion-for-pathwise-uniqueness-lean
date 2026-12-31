import Unified.Local16.FractionGenerator
import Unified.Local16.LogStop

/-! A tested dissipative inequality for the relative clock, with no
integrability assumption on that clock under the original law. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def fracCost (a : Index) (q : ℝ) (R : Ω → ℝ≥0 → ℝ → ℝ) (p : ℝ≥0 × Ω) :=
  ENNReal.ofReal (fracRate a q) * powerRate a R p

theorem fraction_balance [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let W := fun r ω => ENNReal.ofReal (massDifference X Y ω r ^ q)
    (∫⁻ ω in B, W t ω ∂P) +
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) ≤
        ∫⁻ ω in B, W s ω ∂P := by
  intro R W
  let M := fun r ω => massDifference X Y ω r
  let f := powerRate a (positiveGap A ξ γ u v)
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu)
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := positive_gap_equation hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hr : Measurable (powerRate a R) := (rate_predictable a
    (relative_driver_pred ha hx hy)).mono (SheTheorem.predictable_le_ambient F) le_rfl
  let U := fun z => ENNReal.ofReal (leftGap X Y z ^ q) * fracCost a q R z
  let V := fun z => fracPrice a q (leftGap X Y z) * ENNReal.ofReal (f z).toReal
  have hU : Measurable U :=
    (hl.pow_const q).ennreal_ofReal.mul (measurable_const.mul hr)
  have hV : Measurable V :=
    ((fracPrice_meas a q).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  have hswap {K : ℝ≥0 × Ω → ℝ≥0∞} (hk : Measurable K) :
      (∫⁻ r in Ioc s t, ∫⁻ ω in B, K (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ ω in B, ∫⁻ r in Ioc s t, K (r,ω) ∂timeMeasure ∂P :=
    lintegral_lintegral_swap (f := fun r ω => K (r,ω)) hk.aemeasurable
  have hW : (∫⁻ r in Ioc s t, ∫⁻ ω in B, W r ω * fracCost a q R (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U (r,ω) ∂P ∂timeMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (leftGap_fixed hξ hγ hx hy ho
      ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt h.1))] with ω hw
    unfold U
    rw [hw]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (fracNorm_pos hq hq')).ne'
    ENNReal.ofReal_ne_top).mp
  rw [hW, mul_add]
  refine le_trans ?_ (fraction_generator ha hA hξ hγ hx hy ho hq hq' hst hB).symm.le
  refine add_le_add le_rfl ?_
  rw [hswap hU,hswap hV,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (hi.localCost t)] with ω hb
  have hfin : (∫⁻ r in Ioc s t, f (r,ω) ∂timeMeasure) < ∞ := by
    refine (lintegral_mono_set (Ioc_subset_Ioc_left (show 0 ≤ s from bot_le))).trans_lt ?_
    change amplitudeClock a (positiveGap A ξ γ u v) 0 t ω < ∞
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hb
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hf' : Measurable (fun r => f (r,ω)) := hf.comp measurable_prodMk_right
  filter_upwards [ae_lt_top hf' hfin.ne] with r h
  unfold U fracCost
  rw [mul_left_comm (ENNReal.ofReal (_ ^ q)) (ENNReal.ofReal (fracRate a q))]
  exact frac_rate_eq a hq hq' (r,ω) h

end Unified.Local16
