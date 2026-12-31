import Unified.Local16.GapHeat
import Unified.Local16.RegularRoot
import Unified.Local16.UpperBound
import Unified.Local16.MassBias

/-! The heat identity under mass bias for every nonnegative Borel test.
At zero mass the unnormalized numerator is zero, even for an infinite test. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {f : ℝ → ℝ≥0∞}

def normalized (X Y : Paths.Process Ω) (t : ℝ≥0) (f : ℝ → ℝ≥0∞) (ω : Ω) :=
  let ρ := (gapState X Y t ω : Measure ℝ)
  (ρ univ)⁻¹ * ∫⁻ y, f y ∂ρ

theorem project_normalized [F.IsComplete P] (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F t] B) (hf : Measurable f) :
    (∫⁻ ω in B, normalized X Y t f ω ∂Bias.law P (ratio X Y d) T) =
      (ENNReal.ofReal d)⁻¹ * ∫⁻ ω in B, ∫⁻ y, f y ∂(gapState X Y t ω : Measure ℝ) ∂P := by
  have hg : Measurable[F t] (fun ω => (gapState X Y t ω : Measure ℝ)) :=
    measurable_subtypeVal.comp (gap_adapted hx hy ho t)
  have hn : Measurable[F t] (normalized X Y t f) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hg).inv.mul
      ((Measure.measurable_lintegral hf).comp hg)
  have hB' := F.le t B hB
  rw [← lintegral_indicator hB',Bias.project hm (ratio_nonneg ho hd) ht (hn.indicator hB),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne'),
    ← lintegral_indicator hB']
  apply lintegral_congr_ae
  filter_upwards [ho] with ω hw
  by_cases h : ω ∈ B
  · rw [indicator_of_mem h,indicator_of_mem h]
    let ρ := (gapState X Y t ω : Measure ℝ)
    have he : ENNReal.ofReal (massDifference X Y ω t) = ρ univ :=
      (gap_total _ _ (hw t)).symm
    rw [ratio,ENNReal.ofReal_div_of_pos hd,he,div_eq_mul_inv,mul_comm (ρ univ),mul_assoc]
    congr 1
    apply ENNReal.mul_inv_cancel_left'
    · intro hz
      have hzero : ρ = 0 := Measure.measure_univ_eq_zero.mp hz
      change (∫⁻ y, f y ∂ρ) = 0
      simp [hzero]
    · exact fun hz => (measure_ne_top ρ univ hz).elim
  · simp [h]

theorem normalized_heat [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s < t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B)
    (hf : Measurable f) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
      (∫⁻ ω in B, normalized X Y t f ω ∂Q) =
        ∫⁻ ω in B, normalized X Y s (heatBorel ((t:ℝ)-s) f) ω ∂Q := by
  intro Q
  have hpos := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hpos hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hm := ratio_martingale hA hx hy hu hv d
  refine ⟨(mass_bias hA hx hy hu hv ho hd he T).1,?_⟩
  unfold Q
  rw [project_normalized hx.paths.adapted hy.paths.adapted ho hd hm ht (F.mono hst.le _ hB) hf,
    project_normalized hx.paths.adapted hy.paths.adapted ho hd hm (hst.le.trans ht) hB
      (heatBorel_meas _ hf),
    gap_heat_mean ha hA hξ hpos.le hγ.2.le hx hy hu hv ho hst hB hf]

end Unified.Local16
