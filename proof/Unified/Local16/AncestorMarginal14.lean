import Unified.Local16.AncestorEndpoints14
import Unified.Laplace30.Biased

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

theorem gap_real (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (B : Set ℝ) :
    (gap p).toMeasure.real B = p.2.toMeasure.real B-p.1.toMeasure.real B := by
  have he : p.2.toMeasure.real B = p.1.toMeasure.real B+(gap p).toMeasure.real B := by
    rw [← gap_add p ho,FiniteMeasure.toMeasure_add,measureReal_add_apply]
  linarith

/-- The stronger original terminal outcome marginal domination, retaining
the lower state's payoff, rather than dropping it in the route estimate. -/
theorem edgeWeight_le_density (J : Set ℝ) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) :
    edgeWeight J ζ m p ≤ ζ⁻¹ * (payoff J ζ p.1 * ((gap p).toMeasure.real univ/m)) := by
  rw [edgeWeight_exp J p ho]
  have h1 : 1-Real.exp (-((gap p).toMeasure.real J)/ζ) ≤ (gap p).toMeasure.real J/ζ := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-((gap p).toMeasure.real J/ζ))]
  have h2 : (gap p).toMeasure.real J/ζ ≤ (gap p).toMeasure.real univ/ζ :=
    div_le_div_of_nonneg_right (measureReal_mono (subset_univ _)) hζ.le
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h1.trans h2) (payoff_bounds J hζ p.1).1) hm.le).trans_eq ?_
  ring

def rootPair (f : Reader E) (p : FM × FM) (T : ℝ≥0) (z : E) := readPair f p z T
def rootDensity (f : Reader E) (p : FM × FM) (T : ℝ≥0) (m : ℝ) (z : E) :=
  (gap (rootPair f p T z)).toMeasure.real univ / m

theorem rootDensity_meas (hf : Measurable f) (p : FM × FM) (T : ℝ≥0) (m : ℝ) :
    Measurable (rootDensity f p T m) :=
  (((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtypeVal.comp (gap_meas.comp
      ((readPair_meas hf T).comp measurable_prodMk_left)))).ennreal_toReal).div_const m

theorem rootDensity_nonneg (p : FM × FM) (T : ℝ≥0) {m : ℝ} (hm : 0 < m) :
    ∀ z, 0 ≤ rootDensity f p T m z := fun z => div_nonneg measureReal_nonneg hm.le

theorem rootDensity_int (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (T : ℝ≥0) (hT : 0 < T) (m : ℝ) :
    Integrable (rootDensity f p T m) ρ := by
  have hM : Integrable (fun z => (gap (rootPair f p T z)).toMeasure.real univ) ρ := by
    have hV : Measurable (fun z => gap (rootPair f p T z)) :=
      gap_meas.comp ((readPair_meas hf.measurable T).comp measurable_prodMk_left)
    refine ⟨((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp hV)).ennreal_toReal.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e : meanMeasure ρ (fun z => gap (rootPair f p T z)) =
      diffuse (T:ℝ) (gap p).toMeasure := reader_gap_heat hf hh p ho T hT
    have he := mean_lintegral (P:=ρ) hV (measurable_const (a:=(1:ℝ≥0∞)))
    simp only [lintegral_const,one_mul] at he
    rw [e] at he
    rw [← he]
    exact measure_lt_top _ _
  exact hM.div_const _

theorem rootDensity_eq_massDifference (hf : RepresentsFamily sol ρ K f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (T : ℝ≥0) (m : ℝ) :
    ∀ᵐ z ∂ρ, rootDensity f p T m z =
      ((readState f p.2 T z).toMeasure.real univ -
        (readState f p.1 T z).toMeasure.real univ)/m := by
  filter_upwards [hf.ordered p.1 p.2 ho] with z hz
  rw [rootDensity,gap_real _ (hz T) univ]
  rfl

theorem rootDensity_mean (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (T : ℝ≥0) (hT : 0 < T)
    (m : ℝ) :
    (∫ z, rootDensity f p T m z ∂ρ) = (gap p).toMeasure.real univ/m := by
  have hV : Measurable (fun z => gap (rootPair f p T z)) :=
      gap_meas.comp ((readPair_meas hf.measurable T).comp measurable_prodMk_left)
  have he := mean_lintegral (P:=ρ) hV (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [lintegral_const,one_mul] at he
  have e : meanMeasure ρ (fun z => gap (rootPair f p T z)) =
    diffuse (T:ℝ) (gap p).toMeasure := reader_gap_heat hf hh p ho T hT
  rw [e] at he
  have hd : diffuse (T:ℝ) (gap p).toMeasure univ = (gap p).toMeasure univ := by
    rw [diffuse,Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=gaussianReal 0 1),mul_one]
  rw [hd] at he
  have hm : Measurable (fun z : E => (gap (rootPair f p T z)).toMeasure.real univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp hV)).ennreal_toReal
  unfold rootDensity
  rw [integral_div,integral_eq_lintegral_of_nonneg_ae (μ:=ρ)
    (ae_of_all ρ fun z => show 0 ≤ (gap (rootPair f p T z)).toMeasure.real univ from measureReal_nonneg)
    hm.aestronglyMeasurable]
  simp_rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← he]

def rootBias (ρ : Measure E) (f : Reader E) (p : FM × FM) (T : ℝ≥0) (m : ℝ) :=
  Unified.Laplace30.tilted ρ (rootDensity f p T m)

theorem rootBias_prob (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (T : ℝ≥0) (hT : 0 < T)
    {m : ℝ} (hm : 0 < m) (hMass : (gap p).toMeasure.real univ = m) :
    IsProbabilityMeasure (rootBias ρ f p T m) := by
  constructor
  unfold rootBias Unified.Laplace30.tilted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (rootDensity_int hf hh p ho T hT m)
      (ae_of_all _ (rootDensity_nonneg p T hm)),rootDensity_mean hf hh p ho T hT m,hMass,div_self hm.ne']
  norm_num

theorem rootCharge_marginal (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) (T : ℝ≥0) (hT : 0 < T)
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    {A : Set E} (hA : MeasurableSet A) :
    (∫ z in A, edgeWeight J ζ m (rootPair f p T z) ∂ρ) ≤
      ζ⁻¹ * (∫ z in A, payoff J ζ (readState f p.1 T z) ∂rootBias ρ f p T m) := by
  have hpair : Measurable (rootPair f p T) :=
    (readPair_meas hf.measurable T).comp measurable_prodMk_left
  have hi : Integrable (fun z => edgeWeight J ζ m (rootPair f p T z)) ρ :=
    (integrable_const _).mono' ((edgeWeight_meas hJ ζ m).comp hpair).aestronglyMeasurable
      (ae_of_all _ fun z => edgeWeight_abs J hζ hm _)
  have hd := rootDensity_int hf hh p ho T hT m
  have hD := rootDensity_meas hf.measurable p T m
  have hq : Measurable (fun z : E => payoff J ζ (readState f p.1 T z)) :=
    (payoff_meas hJ ζ).comp (readState_meas hf.measurable p.1 T)
  have hb : ∀ᵐ z ∂ρ, ‖payoff J ζ (readState f p.1 T z)‖ ≤ 1 := ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (payoff_bounds J hζ _).1]
    exact (payoff_bounds J hζ _).2
  have hprod : Integrable (fun z => payoff J ζ (readState f p.1 T z) * rootDensity f p T m z) ρ :=
    hd.bdd_mul hq.aestronglyMeasurable hb
  have hI : Integrable (fun z => ζ⁻¹ * (payoff J ζ (readState f p.1 T z) * rootDensity f p T m z)) ρ :=
    hprod.const_mul ζ⁻¹
  rw [rootBias,Unified.Laplace30.tilted_event hD (ae_of_all _ (rootDensity_nonneg p T hm)) hA,
    ← integral_const_mul]
  apply integral_mono_ae hi.integrableOn
  · exact hI.integrableOn.congr (ae_of_all _ fun z => by simp only [Pi.mul_apply]; ring)
  · filter_upwards [ae_restrict_of_ae (hf.ordered p.1 p.2 ho)] with z hz
    have h := edgeWeight_le_density J hζ hm (rootPair f p T z) (hz T)
    exact h.trans_eq (by unfold rootDensity rootPair; simp only [Pi.mul_apply,readPair,readState]; ring)

#print axioms gap_real
#print axioms edgeWeight_le_density
#print axioms rootDensity_int
#print axioms rootDensity_eq_massDifference
#print axioms rootDensity_mean
#print axioms rootBias_prob
#print axioms rootCharge_marginal
end Unified.Local16.Ancestor14
