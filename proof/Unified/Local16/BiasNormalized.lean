import Unified.Local16.BiasHeatMoment
import Unified.Local16.BiasPrefixProfile
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω}

def gapProbability (X Y : Paths.Process Ω) (t : ℝ≥0) (w : Ω) : Measure ℝ :=
  let ρ := (gapState X Y t w : Measure ℝ)
  (ρ univ)⁻¹ • ρ

theorem normalized_eq_integral (t : ℝ≥0) (f : ℝ → ℝ≥0∞) (w : Ω) :
    normalized X Y t f w = ∫⁻ y, f y ∂gapProbability X Y t w := by
  unfold gapProbability normalized
  rw [lintegral_smul_measure,smul_eq_mul]

theorem gapProbability_prob {t : ℝ≥0} {w : Ω}
    (ord : (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (pos : 0 < massDifference X Y w t) : IsProbabilityMeasure (gapProbability X Y t w) := by
  constructor
  unfold gapProbability
  rw [Measure.smul_apply,smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · change ((X t w : Measure ℝ) - (Y t w : Measure ℝ)) univ ≠ 0
    rw [gap_total _ _ ord]
    exact (ENNReal.ofReal_pos.mpr pos).ne'
  · exact measure_ne_top _ _

theorem normalized_add_const {t : ℝ≥0} {w : Ω} [IsProbabilityMeasure (gapProbability X Y t w)]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    normalized X Y t (fun y => f y+c) w = normalized X Y t f w+c := by
  rw [normalized_eq_integral,normalized_eq_integral,lintegral_add_left hf,lintegral_const,measure_univ,mul_one]

theorem normalized_square_le_fourth {t : ℝ≥0} {w : Ω} [IsProbabilityMeasure (gapProbability X Y t w)] :
    (normalized X Y t squareTest w)^2 ≤ normalized X Y t fourthTest w := by
  rw [normalized_eq_integral,normalized_eq_integral]
  let ρ := gapProbability X Y t w
  have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hp (f := squareTest) (g := fun _ => 1)
    (by unfold squareTest; fun_prop) aemeasurable_const
  have e : (fun z : ℝ => squareTest z ^(2:ℝ)) = fourthTest := by
    funext z
    rw [squareTest,ENNReal.rpow_two,← ENNReal.ofReal_pow (sq_nonneg _),fourthTest]
    congr 1; ring
  simp only [Pi.mul_apply,mul_one,one_rpow,lintegral_const,measure_univ,mul_one,e] at h
  have hsimple : (∫⁻ a, squareTest a ∂ρ) ≤ (∫⁻ a, fourthTest a ∂ρ)^(1/2:ℝ) := by simpa using h
  have hh := ENNReal.rpow_le_rpow hsimple (show 0 ≤ (2:ℝ) by norm_num)
  rw [← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_two] at hh
  exact hh

theorem normalized_meas_actual [IsProbabilityMeasure P] [F.IsComplete P]
    (hx : Adapted F X) (hy : Adapted F Y)
    (ord : ∀ᵐ w ∂P, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable[F t] (normalized X Y t f) := by
  have hg : Measurable[F t] (fun w => (gapState X Y t w : Measure ℝ)) :=
    measurable_subtypeVal.comp (gap_adapted hx hy ord t)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hg).inv.mul ((Measure.measurable_lintegral hf).comp hg)

def NormalizedHeatInput (Q : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ 2 → ∀ E : Set Ω, MeasurableSet[F s] E →
    ∀ f : ℝ → ℝ≥0∞, Measurable f →
    (∫⁻ w in E, normalized X Y t f w ∂Q) =
      ∫⁻ w in E, normalized X Y s (heatBorel ((t:ℝ)-s) f) w ∂Q

theorem normalized_square_heat_event
    (heat : NormalizedHeatInput Q F X Y)
    (ord : ∀ᵐ w ∂Q, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    {s t : ℝ≥0} (hst : s < t) (ht : t ≤ 2) {E : Set Ω} (he : MeasurableSet[F s] E) :
    (∫⁻ w in E, normalized X Y t squareTest w ∂Q) =
      ∫⁻ w in E, normalized X Y s squareTest w+ENNReal.ofReal ((t:ℝ)-s) ∂Q := by
  rw [heat s t hst ht E he squareTest (by unfold squareTest; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ord,ae_restrict_of_ae pos] with w hw hp
  letI := gapProbability_prob (hw s) (hp s (hst.le.trans ht))
  have eq : heatBorel ((t:ℝ)-s) squareTest = fun y => squareTest y+ENNReal.ofReal ((t:ℝ)-s) := by
    funext y; exact heatBorel_square (by exact sub_nonneg.mpr (by exact_mod_cast hst.le)) y
  rw [eq,normalized_add_const (by unfold squareTest; fun_prop)]

theorem normalized_fourth_heat_event
    (heat : NormalizedHeatInput Q F X Y)
    (ord : ∀ᵐ w ∂Q, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    {s t : ℝ≥0} (hst : s < t) (ht : t ≤ 2) {E : Set Ω} (he : MeasurableSet[F s] E) :
    (∫⁻ w in E, normalized X Y t fourthTest w ∂Q) ≤
      ∫⁻ w in E, 8*(normalized X Y s fourthTest w+ENNReal.ofReal (((t:ℝ)-s)^2)*gaussFourth) ∂Q := by
  rw [heat s t hst ht E he fourthTest (by unfold fourthTest; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae ord,ae_restrict_of_ae pos] with w hw hp
  letI := gapProbability_prob (hw s) (hp s (hst.le.trans ht))
  rw [normalized_eq_integral,normalized_eq_integral]
  refine (lintegral_mono (heatBorel_fourth (by exact sub_nonneg.mpr (by exact_mod_cast hst.le)))).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_add_right fourthTest measurable_const,lintegral_const,measure_univ,mul_one]

end Unified.Local16
#print axioms Unified.Local16.normalized_square_le_fourth
#print axioms Unified.Local16.normalized_square_heat_event
#print axioms Unified.Local16.normalized_fourth_heat_event
