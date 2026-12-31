import Actual.Display
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open SheTheorem Metric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {Z : Ω → Space} {m : ℕ} {c : Node} {P : Measure Ω} {v : Paths.Field Ω}

theorem field_average (hv : Paths.PredictableField F.predictable v)
    (hc : 2 ≤ c.1) (m : ℕ) :
    Measurable[F (start m c)] (fun ω => coeff m c (value (slices v ω))) := by
  let t := start m c
  let : MeasurableSpace Ω := F t
  let p : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hp : Measurable p := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hm : Measurable (fun z : Ω × Plane => v (p z.2.1).val z.1 z.2.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
    exact hu.comp (((measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hp.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have h := (NNReal.continuous_coe.measurable.comp hm).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Limit.past m c))
  simp only [coeff,setAverage_eq,smul_eq_mul]
  apply measurable_const.mul
  convert h.measurable using 1
  ext ω
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have ht : z.1.toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr (by rw [show (t:ℝ) = _ from start_eq hc];exact (earlier hc hz).1.2)
  simp [p,min_eq_left ht,value,slices]

theorem field_known [F.IsComplete P] (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read Z v) (hc : 2 ≤ c.1) (m : ℕ) :
    Measurable[F (start m c)] (fun ω => observe m c (Z ω)) := by
  have he : ∀ᵐ ω ∂P, observe m c (Z ω) = coeff m c (value (slices v ω)) := by
    have hs : Limit.past m c ⊆ Limit.strip (start m c) := by
      rw [Limit.strip,start_eq hc]
      exact earlier hc
    filter_upwards [represent_box coords hr hv (start m c)] with ω hw
    rw [on_strip] at hw
    simp only [observe,coeff,setAverage_eq]
    congr 1
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset hs hw).mono fun z hz => congrArg NNReal.toReal hz
  intro U hU
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ((field_average hv hc m) hU)
    (he.mono fun ω h => by simp [h])

theorem past_le [F.IsComplete P] (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read Z v) (t : ℝ≥0) : seen Z t ≤ F t :=
  iSup_le fun m => iSup_le fun _ => iSup_le fun hc => iSup_le fun h =>
    ((field_known hv hr hc m).mono (F.mono h) le_rfl).comap_le

theorem seen_iff [F.IsComplete P] (hZ : Measurable Z) :
    (∀ t, seen Z t ≤ F t) ↔ ∃ v : Paths.Field Ω,
      Paths.PredictableField F.predictable v ∧ represents P read Z v := by
  constructor
  · intro h
    have hf : pastFilter hZ ≤ F := h
    exact ⟨display Z,display_pred hf,by
      simpa only [path_display hf] using (path_rep (P:=P) (ae_of_all _ (display_valid hf)))⟩
  · rintro ⟨v,hv,hr⟩
    exact past_le hv hr

end SHEClosed.Actual.PathSpace
