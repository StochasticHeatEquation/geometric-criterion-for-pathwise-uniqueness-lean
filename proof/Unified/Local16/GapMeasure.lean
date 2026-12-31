import Unified.Local16.MeanMeasure
import Unified.Local16.Projection
import Mathlib.MeasureTheory.Measure.Sub

/-! Measurability and normalization of the actual difference measure.
All order assumptions are almost sure, in the original complete filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} {X Y : Paths.Process Ω} {t : ℝ≥0} {f : ℝ → ℝ≥0∞}

def gapState (X Y : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) : FiniteMeasure ℝ :=
  ⟨(X t ω : Measure ℝ) - (Y t ω : Measure ℝ),inferInstance⟩

theorem gap_adapted [F.IsComplete P] (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ)) :
    Adapted F (gapState X Y) := by
  intro r
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hx' : Measurable[F r] (fun ω => (X r ω : Measure ℝ) B) :=
    (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp (hx r))
  have hy' : Measurable[F r] (fun ω => (Y r ω : Measure ℝ) B) :=
    (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp (hy r))
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq ((hx'.sub hy') hS) (μ := P)
  filter_upwards [ho] with ω hw
  simp only [mem_preimage,Measure.sub_apply hB (hw r),Pi.sub_apply]

theorem gap_total (U V : FiniteMeasure ℝ) (ho : (V : Measure ℝ) ≤ (U : Measure ℝ)) :
    ((U : Measure ℝ) - (V : Measure ℝ)) univ =
      ENNReal.ofReal ((U.mass : ℝ) - (V.mass : ℝ)) := by
  rw [Measure.sub_apply MeasurableSet.univ ho,← FiniteMeasure.ennreal_mass,
    ← FiniteMeasure.ennreal_mass,ENNReal.ofReal_sub _ (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal]

theorem mean_add_gap {U V W : Ω → FiniteMeasure ℝ}
    (hu : Measurable U) (hv : Measurable V) (hw : Measurable W)
    (he : ∀ᵐ ω ∂P, (U ω : Measure ℝ) = (W ω : Measure ℝ) + (V ω : Measure ℝ)) :
    meanMeasure P U = meanMeasure P W + meanMeasure P V := by
  ext B hB
  have h (Z : Ω → FiniteMeasure ℝ) (hz : Measurable Z) :
      meanMeasure P Z B = ∫⁻ ω, (Z ω : Measure ℝ) B ∂P :=
    Measure.bind_apply hB (measurable_subtypeVal.comp hz).aemeasurable
  have hm : Measurable (fun ω => (W ω : Measure ℝ) B) :=
    (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp hw)
  rw [add_apply,h U hu,h W hw,h V hv,← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [he] with ω h
  rw [h,add_apply]

end Unified.Local16
