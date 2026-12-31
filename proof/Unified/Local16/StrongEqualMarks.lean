import Unified.Local16.StrongReflect
import Unified.BridgeDomain

/- The strict-past section identity is converted to full marked intensity.
Both the old field and the path reader thus use the same genuinely
compensated integral, including every mark level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance EqualMarks_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

open Stable

theorem time_preserving :
    MeasurePreserving NNReal.toReal ((volume : Measure ℝ).comap NNReal.toReal) time := by
  have hc := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  refine ⟨hc.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply hc.measurable hS,
    Measure.comap_preimage _ _ hc.injective hc.measurable
      (fun _ h => (hc.measurableSet_image' h).nullMeasurableSet) hS,NNReal.range_coe]
  unfold time
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici,Measure.restrict_apply hS]

theorem same_marks {u v : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (he : SameSections P u v)
    {f : ℝ → ℝ} (hf : Measurable f) (b : Fixed δ.val) (γ : ℝ) :
    (fun z => markField 1 (amplitude b.scheme γ u) f z.1 z.2) =ᵐ[P.prod (intensity δ)]
    (fun z => markField 1 (amplitude b.scheme γ v) f z.1 z.2) := by
  have h₁ := markField_predictable (amplitude_pred b.scheme γ hu) 1 hf
  have h₂ := markField_predictable (amplitude_pred b.scheme γ hv) 1 hf
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h₁.measurable h₂.measurable)).mpr
  filter_upwards [he] with w hw
  have e₁ := markField_measurable (amplitude_pred b.scheme γ hu) 1 hf w
  have e₂ := markField_measurable (amplitude_pred b.scheme γ hv) 1 hf w
  unfold intensity
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun e₁ e₂)).mpr
  filter_upwards [time_preserving.quasiMeasurePreserving.ae hw] with s hs
  have es : ∀ᵐ y ∂(volume : Measure ℝ), u s w y = v s w y := by simpa using hs
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae es] with z hz
  simp only [markField,amplitude,Fixed.scheme,hz]

end Unified.Local16.Strong

#check @Unified.Local16.Strong.time_preserving
#print axioms Unified.Local16.Strong.time_preserving
#check @Unified.Local16.Strong.same_marks
#print axioms Unified.Local16.Strong.same_marks
