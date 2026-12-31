import DotL11Untilt

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a b C s v A : ℝ} {p z g : ℝ → Ω → ℝ}
  {M : ℝ≥0 → Ω → ℝ}
set_option maxHeartbeats 1600000

/-- Pull out an arbitrary integrable predictable weight on a past event,
not only on the full sample space. -/
theorem weighted_event (hm : Martingale M F P) {i j : ℝ≥0} (hij : i ≤ j)
    {G : Set Ω} (hG : MeasurableSet[F i] G) {f : Ω → ℝ}
    (hf : Measurable[F i] f) (hi : Integrable (fun ω => f ω * M j ω) P) :
    (∫ ω in G, f ω * M j ω ∂P) = ∫ ω in G, f ω * M i ω ∂P := by
  have hc := hm.condExp_ae_eq hij
  have hd := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi (hm.integrable j)
  change (∫ ω in G, (f * M j) ω ∂P) = _
  have hi' : Integrable (f * M j) P := hi
  rw [← setIntegral_condExp (F.le i) hi' hG]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hc] with ω hd' hc'
  rw [hd',Pi.mul_apply,hc']

theorem Rate.event_pair (h : Rate F a b C p) (hm : Martingale M F P)
    (hv : v ∈ Icc a b) (hsv : s ≤ v) {G : Set Ω}
    (hG : MeasurableSet[F (clock b v)] G)
    (hi : Integrable (fun ω => slope b p v ω * M (clock b s) ω) P)
    (hz : ∀ᵐ ω ∂P, z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ ω, g v ω = z v ω * p v ω) :
    (∫ ω in G, slope b p v ω * M (clock b s) ω ∂P) = ∫ ω in G, g v ω ∂P := by
  have hle : clock b v ≤ clock b s := Real.toNNReal_mono (sub_le_sub_left hsv b)
  have hw : Measurable[F (clock b v)] (slope b p v) :=
    (h.accrued v hv).exp.mul (h.past v hv)
  rw [weighted_event hm hle hG hw hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hz] with ω he
  rw [hg,he,slope]
  ring

theorem Rate.event_old (h : Rate F a b C p) (hm : Martingale M F P)
    {t s v : ℝ} (hv : v ∈ Icc a b) (hvs : s ≤ v) (hts : t ≤ s)
    {G : Set Ω} (hG : MeasurableSet[F (clock b s)] G)
    (hi : Integrable (fun ω => slope b p v ω * M (clock b t) ω) P) :
    (∫ ω in G, slope b p v ω * M (clock b t) ω ∂P) =
      ∫ ω in G, slope b p v ω * M (clock b s) ω ∂P := by
  have hle : clock b s ≤ clock b t := Real.toNNReal_mono (sub_le_sub_left hts b)
  have hvle : clock b v ≤ clock b s := Real.toNNReal_mono (sub_le_sub_left hvs b)
  have hw : Measurable[F (clock b s)] (slope b p v) :=
    ((h.accrued v hv).exp.mul (h.past v hv)).mono (F.mono hvle) le_rfl
  exact weighted_event hm hle hG hw hi

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.weighted_event
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.event_pair
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.event_old
