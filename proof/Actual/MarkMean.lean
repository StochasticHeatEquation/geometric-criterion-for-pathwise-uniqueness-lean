import Actual.Activity
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {α : Index} {k : ℕ} (L : Limit.Layer α k)

def lawMarks := ((marks α).restrict L.S).map L.tag

def mean := ∫ z, max z 0 ∂lawMarks L

theorem mean_pos : 0 ≤ mean L := integral_nonneg fun _ => le_max_right _ _

theorem marks_finite : IsFiniteMeasure (lawMarks L) := by
  constructor
  rw [lawMarks,Measure.map_apply L.borel MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr L.finite

theorem mean_finite : Integrable (fun z => max z 0) (lawMarks L) := by
  have : IsFiniteMeasure (lawMarks L) := marks_finite L
  apply (integrable_const (μ:=lawMarks L) (k:ℝ)).mono'
    (measurable_id.max measurable_const).aestronglyMeasurable
  refine (ae_map_iff L.borel.aemeasurable (measurableSet_le
    (measurable_id.max measurable_const).norm measurable_const)).mpr ?_
  filter_upwards [ae_restrict_mem L.measurable] with z hz
  rw [id_eq,max_eq_left (L.limits z hz).1,Real.norm_of_nonneg (L.limits z hz).1]
  exact (L.limits z hz).2

abbrev baseTime := (volume : Measure ℝ).comap NNReal.toReal

def timeSlice (t : ℝ) := {s : ℝ≥0 | 0 < s ∧ (s:ℝ) < t}

theorem mapped_time (t : ℝ) :
    (baseTime.restrict (timeSlice t)).map NNReal.toReal = volume.restrict (Ioo 0 t) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : NNReal.toReal ⁻¹' Ioo (0:ℝ) t = timeSlice t := by
    ext z
    simp [timeSlice]
  rw [← hp,← Measure.restrict_map he.measurable measurableSet_Ioo,baseTime,
    he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo (0:ℝ) t ⊆ Ici 0 from fun _ hx => hx.1.le)]

theorem intensity_time (t : ℝ) :
    (Limit.select L (intensity α)).restrict (earlier t) =
      (baseTime.restrict (timeSlice t)).prod (volume.prod (lawMarks L)) := by
  have : SigmaFinite baseTime := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have : IsFiniteMeasure (lawMarks L) := marks_finite L
  have he : earlier t = timeSlice t ×ˢ univ := by ext z; simp [earlier,timeSlice]
  rw [Limit.projected,he,← Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem inner_mean {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun z : ℝ × ℝ => g z.1 * max z.2 0) (volume.prod (lawMarks L)) ∧
    (∫ z : ℝ × ℝ, g z.1 * max z.2 0 ∂volume.prod (lawMarks L)) =
      (∫ y, g y) * mean L := by
  have : IsFiniteMeasure (lawMarks L) := marks_finite L
  have hi := hg.mul_prod (mean_finite L)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul,integral_mul_const]
  rfl

theorem shot_mean {b : Profile} (hb : Measurable (Function.uncurry b))
    (hp : ∀ r y, 0 ≤ b r y) {B : ℝ} (hu : ∀ r y, ‖b r y‖ ≤ B) (t x : ℝ) :
    Limit.shot (Limit.select L (intensity α)) (fun z => b z.1 z.2.1 * max z.2.2 0) t x =
      mean L * loss b t x := by
  have : SigmaFinite baseTime := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have : IsFiniteMeasure (lawMarks L) := marks_finite L
  let K := fun z : Point =>
    (heatKernel (t-z.1) (x-z.2.1) * b z.1 z.2.1) * max z.2.2 0
  have hm : Measurable K := by
    have hk : Measurable (fun z : Point => heatKernel (t-z.1) (x-z.2.1)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
      fun_prop
    exact (hk.mul (hb.comp (f:=fun z : Point => ((z.1:ℝ),z.2.1))
      (by fun_prop))).mul (measurable_snd.snd.max measurable_const)
  have hn (z : Point) : 0 ≤ K z :=
    mul_nonneg (mul_nonneg (heatKernel_nonneg _ _) (hp _ _)) (le_max_right _ _)
  have h := bounded_convolution_integrable hb hp hu t x
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have heq : ∀ᵐ r ∂baseTime.restrict (timeSlice t),
      Integrable (fun z => K (r,z)) (volume.prod (lawMarks L)) ∧
      (∫ z, K (r,z) ∂volume.prod (lawMarks L)) = smoothed b t x r * mean L := by
    have hs : MeasurableSet (timeSlice t) :=
      (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_id).inter
        (measurableSet_lt measurable_coe_nnreal_real (measurable_const (a:=t)))
    filter_upwards [ae_restrict_mem hs] with r hr
    exact inner_mean L (h.1 _ ⟨NNReal.coe_pos.mpr hr.1,hr.2⟩)
  have hi : Integrable K ((baseTime.restrict (timeSlice t)).prod (volume.prod (lawMarks L))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨heq.mono fun _ hr => hr.1,?_⟩
    have ht := h.2
    unfold IntegrableOn at ht
    rw [← mapped_time,he.integrable_map_iff] at ht
    apply (ht.mul_const (mean L)).congr
    filter_upwards [heq] with r hr
    simp only [Real.norm_of_nonneg (hn _)]
    exact hr.2.symm
  rw [past_shot,intensity_time]
  simp_rw [← mul_assoc]
  change (∫ z, K z ∂(baseTime.restrict (timeSlice t)).prod (volume.prod (lawMarks L))) = _
  rw [integral_prod _ hi,integral_congr_ae (heq.mono fun _ hr => hr.2),integral_mul_const,
    ← he.integral_map (smoothed b t x),mapped_time,mul_comm]
  rfl

end SHEClosed.Actual.Driven
