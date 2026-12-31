import Unified.DotTakeover.OccupationPi
import Unified.DotTakeover.OccupationSplit
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

section general
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)

include hm0 hx hy ho mart in
theorem gap_obs_integrable (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun w => obs (gapState X Y t w) B) P := by
  refine obs_integrable ((gap_adapted hx hy ho).measurable) ?_ hB
  apply ((mart.integrable t).const_mul m0).congr
  filter_upwards [ho] with w hw
  have he := gap_total (X t w) (Y t w) (hw t)
  have hn : 0 ≤ massDifference X Y w t := by
    have h := obs_mono (X t w) (Y t w) (hw t) univ
    simpa [obs,Measure.real,← FiniteMeasure.ennreal_mass,massDifference,sub_nonneg] using h
  have he' : obs (gapState X Y t w) univ = massDifference X Y w t := by
    change (((X t w).toMeasure-(Y t w).toMeasure) univ).toReal = _
    rw [he,show ((X t w).mass : ℝ)-(Y t w).mass = massDifference X Y w t from rfl,ENNReal.toReal_ofReal hn]
  have hmass : obs (gapState X Y t w) univ = ((gapState X Y t w).mass : ℝ) := by
    simp [obs,Measure.real,← FiniteMeasure.ennreal_mass]
  change m0*ratio X Y m0 t w = ((gapState X Y t w).mass : ℝ)
  rw [← hmass,he',ratio]
  field_simp

include hx hy ho in
theorem gap_obs_meas (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable[F t] (fun w => obs (gapState X Y t w) B) :=
  (obs_meas B hB).comp (gap_adapted hx hy ho t)

include hx hy ho in
theorem pi_integrable {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun w => (piMass X Y t B w).toReal) (Bias.law P (ratio X Y m0) T) := by
  apply (integrable_const (1:ℝ)).mono'
    (((piMass_meas hx hy ho t hB).mono (F.le t) le_rfl).ennreal_toReal.aestronglyMeasurable)
  exact ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (piMass_le_one X Y t B w)

include hx hy ho in
theorem pi_event_upper {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) {H : Set Ω} (hH : MeasurableSet H) :
    (∫ w in H, (piMass X Y t B w).toReal ∂Bias.law P (ratio X Y m0) T) ≤
      (Bias.law P (ratio X Y m0) T).real H := by
  have h := setIntegral_mono_on (pi_integrable hx hy ho (m0:=m0) t hB (T:=T)).integrableOn
    (integrable_const (1:ℝ)).integrableOn hH (fun w _ => ENNReal.toReal_mono ENNReal.one_ne_top (piMass_le_one X Y t B w))
  simpa using h

include hm0 ho mart in
theorem event_mass {t T : ℝ≥0} (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (Bias.law P (ratio X Y m0) T).real A =
      m0⁻¹* ∫ w in A, obs (gapState X Y t w) univ ∂P := by
  unfold Measure.real
  rw [Bias.event mart (ratio_nonneg ho hm0) ht hA]
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (μ:=P.restrict A) (ae_restrict_of_ae ((ratio_nonneg ho hm0).mono fun w h => h t)))]
  rw [← integral_const_mul]
  apply setIntegral_congr_ae (F.le t _ hA)
  filter_upwards [ho] with w hw _
  have h := gap_total (X t w) (Y t w) (hw t)
  have hh : 0 ≤ massDifference X Y w t := by
    have h' := obs_mono (X t w) (Y t w) (hw t) univ
    simpa [obs,Measure.real,← FiniteMeasure.ennreal_mass,massDifference,sub_nonneg] using h'
  change ratio X Y m0 t w = m0⁻¹ * (((X t w).toMeasure-(Y t w).toMeasure) univ).toReal
  rw [h,show ((X t w).mass : ℝ)-(Y t w).mass = massDifference X Y w t from rfl,ENNReal.toReal_ofReal hh,ratio]
  ring

include hm0 hx hy ho mart in
theorem small_mass_projection {t T : ℝ≥0} (ht : t ≤ T) {η C1 : ℝ}
    (hη : 0 < η) (hC1 : 0 ≤ C1) {B B1 : Set ℝ} (hB : MeasurableSet B) (hB1 : MeasurableSet B1)
    (hsub : B ⊆ B1) {A : Set Ω} (hA : MeasurableSet[F t] A)
    (hwin : ∀ᵐ w ∂P, w∈A → obs (Y t w) B1 ≤ C1*η ∧ obs (gapState X Y t w) univ ≤ η) :
    (∫ w in A, (piMass X Y t B w).toReal ∂Bias.law P (ratio X Y m0) T) ≤
      m0⁻¹*(Real.exp (C1+1)*η)*(∫ w in A, laplace η B (Y t w)-laplace η B (X t w) ∂P) := by
  rw [project_pi_real hm0 hx hy ho mart ht hB hA,mul_assoc]
  apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm0.le)
  rw [← integral_const_mul]
  have iY := laplace_integrable (Z:=Y t) hy.measurable hη hB (P:=P)
  have iX := laplace_integrable (Z:=X t) hx.measurable hη hB (P:=P)
  apply integral_mono_ae (gap_obs_integrable hm0 hx hy ho mart t hB).integrableOn
    ((iY.sub iX).const_mul _).integrableOn
  filter_upwards [ae_restrict_of_ae ho,ae_restrict_of_ae hwin,ae_restrict_mem (F.le t _ hA)] with w hw hA' hMem
  exact on_small_mass_laplace hη hC1 (hw t) hB hsub (hA' hMem).1 (hA' hMem).2

end general
end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.gap_obs_integrable
#print axioms Unified.DotTakeover.Occupation.pi_event_upper
#print axioms Unified.DotTakeover.Occupation.event_mass
#print axioms Unified.DotTakeover.Occupation.small_mass_projection

