import Unified.DotTakeover.OccupationCore
import Unified.DotTakeover.OccupationFirst
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def piMass {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) (B : Set ℝ) (w : Ω) :=
  let ν := (gapState X Y t w).toMeasure
  (ν univ)⁻¹*ν B

theorem piMass_le_one {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) (B : Set ℝ) (w : Ω) :
    piMass X Y t B w ≤ 1 := by
  unfold piMass
  dsimp
  let ν := (gapState X Y t w).toMeasure
  change (ν univ)⁻¹*ν B ≤ 1
  by_cases h : ν univ = 0
  · rw [show ν B=0 from le_antisymm ((measure_mono (subset_univ B)).trans_eq h) bot_le,mul_zero]
    exact zero_le
  · calc
      _ ≤ (ν univ)⁻¹*ν univ := by
        have hmono : ν B ≤ ν univ := measure_mono (subset_univ B)
        gcongr
      _ = 1 := ENNReal.inv_mul_cancel h (measure_ne_top _ _)

theorem piMass_meas {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [F.IsComplete P] {X Y : Paths.Process Ω}
    (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable[F t] (piMass X Y t B) := by
  have h := measurable_subtypeVal.comp (gap_adapted hx hy ho t)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h).inv.mul
    ((Measure.measurable_coe hB).comp h)

theorem piMass_univ {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) (w : Ω) :
    piMass X Y t univ w = if (gapState X Y t w).toMeasure univ = 0 then 0 else 1 := by
  unfold piMass
  dsimp
  by_cases h : (gapState X Y t w).toMeasure univ = 0
  · rw [if_pos h,h,mul_zero]
  · rw [if_neg h,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem project_pi {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P) {t T : ℝ≥0} (ht : t ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫⁻ w in A, piMass X Y t B w ∂Bias.law P (ratio X Y m0) T) =
      (ENNReal.ofReal m0)⁻¹ * ∫⁻ w in A, (gapState X Y t w).toMeasure B ∂P := by
  have hh := project_normalized hx hy ho hm0 mart ht hA (measurable_const.indicator hB : Measurable (B.indicator (fun _ : ℝ => (1:ℝ≥0∞))))
  simp only [normalized,lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hh
  exact hh

theorem project_pi_real {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P) {t T : ℝ≥0} (ht : t ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) {A : Set Ω} (hA : MeasurableSet[F t] A) :
    (∫ w in A, (piMass X Y t B w).toReal ∂Bias.law P (ratio X Y m0) T) =
      m0⁻¹ * ∫ w in A, obs (gapState X Y t w) B ∂P := by
  have h := congrArg ENNReal.toReal (project_pi hm0 hx hy ho mart ht hB hA)
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm0.le] at h
  have hg : Measurable (fun w => (gapState X Y t w).toMeasure B) :=
    (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp
      ((gap_adapted hx hy ho t).mono (F.le t) le_rfl))
  rw [integral_toReal (((piMass_meas hx hy ho t hB).mono (F.le t) le_rfl).aemeasurable)
      (ae_of_all _ fun w => lt_of_le_of_lt (piMass_le_one X Y t B w) ENNReal.one_lt_top)]
  change _ = m0⁻¹ * ∫ w in A, ((gapState X Y t w).toMeasure B).toReal ∂P
  rw [integral_toReal hg.aemeasurable (ae_of_all _ fun w => measure_lt_top (gapState X Y t w).toMeasure B)]
  exact h

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.piMass_le_one
#print axioms Unified.DotTakeover.Occupation.project_pi
#print axioms Unified.DotTakeover.Occupation.project_pi_real

