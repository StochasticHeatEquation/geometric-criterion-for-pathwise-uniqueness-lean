import Unified.Local16.Bias
import Unified.Local16.Left

/-! Deterministic compensator side of the mass change. A predictable
integrand can be unbounded. On the deterministic mean measure the
terminal likelihood can be replaced by its positive left-limit version. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Bias

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {s T : ℝ≥0}
  {k : Ω × Point → ℝ}

theorem project (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hst : s ≤ T) {f : Ω → ℝ≥0∞} (hf : Measurable[F s] f) :
    (∫⁻ ω, f ω ∂law P Z T) = ∫⁻ ω, ENNReal.ofReal (Z s ω) * f ω ∂P := by
  have he : (law P Z T).trim (F.le s) = (law P Z s).trim (F.le s) := by
    apply @Measure.ext Ω (F s)
    intro B hB
    rw [trim_measurableSet_eq _ hB,trim_measurableSet_eq _ hB,
      event hm hn hst hB,event hm hn le_rfl hB]
  rw [← lintegral_trim (F.le s) hf, he, lintegral_trim _ hf,law,
    lintegral_withDensity_eq_lintegral_mul _ ((hm.1 s).measurable.mono
      (F.le s) le_rfl).ennreal_ofReal (hf.mono (F.le s) le_rfl)]
  rfl

theorem section_meas (hk : MarkedPredictable F k) (p : Point) :
    Measurable[F p.1] (fun ω => k (ω,p)) := by
  let : MeasurableSpace Ω := F p.1
  let r : Iic p.1 := ⟨p.1,mem_Iic.mpr le_rfl⟩
  have he : @Measurable Ω (ℝ≥0 × Ω) (F p.1) F.predictable (fun ω => (p.1,ω)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := p.1)).comp
      (measurable_prodMk_left (x := r))
  unfold MarkedPredictable at hk
  have hv := Measurable.comp hk (he.prodMk (measurable_const (a := p.2)))
  exact hv

def leftWeight (Z : ℝ≥0 → Ω → ℝ) (z : Ω × Point) :=
  (upperLeft Z (z.2.1,z.1)).toReal

theorem leftWeight_pred (hm : Adapted F Z) : MarkedPredictable F (leftWeight Z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (upperLeft_pred hm).ennreal_toReal.comp measurable_fst

theorem project_mean (a : Index) (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (he : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, Function.leftLim (fun s => Z s ω) t = Z t ω)
    (hk : MarkedPredictable F k) (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂intensity a ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (leftWeight Z (ω,p)) *
        ENNReal.ofReal (k (ω,p)) ∂intensity a ∂P := by
  let : IsProbabilityMeasure (law P Z T) := probability hm hn h0 T
  have ha : Adapted F Z := fun t => (hm.1 t).measurable
  have hl := (leftWeight_pred ha).measurable.ennreal_ofReal
  conv_lhs => rw [lintegral_lintegral_swap hk.measurable.ennreal_ofReal.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap (hl.mul hk.measurable.ennreal_ofReal).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (before_meas T),ae_restrict_of_ae (no_fixed_time a 0)] with p hp hz
  have ht : 0 < p.1 := pos_of_ne_zero hz
  rw [project hm hn (show p.1 ≤ T from hp) (section_meas hk p).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hc,he p.1 ht,hn] with ω hw hv h
  rw [leftWeight,upperLeft_eq hw ht,hv,ENNReal.toReal_ofReal (h p.1)]

end Unified.Local16.Bias
