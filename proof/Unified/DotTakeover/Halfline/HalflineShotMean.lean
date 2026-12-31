import Unified.DotTakeover.Halfline.HalflineGenerated
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed ProbabilityTheory
variable {H : Set ℝ} {d : ℝ} (p : Scheme) (side : H = Ioi d ∨ H = Iio d)
theorem killed_past_shot (ν : Measure Point) (w : Point → ℝ) (t x : ℝ) :
    killedShot H d ν w t x = ∫ z in earlier t, killed H d (t-z.1) x z.2.1 * w z ∂ν := by
  unfold killedShot
  rw [← integral_indicator (earlier_meas t)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : (z.1:ℝ) < t
  · simp [earlier,h,indicator,mul_ite]
  · simp [earlier,h,killed,heatKernel]

variable {α : Index} {k : ℕ} (L : Limit.Layer α k)
include side in
theorem killed_shot_mean (u : Driven.Profile) (hm : Measurable (Function.uncurry u)) (hu : p.A = univ) (t x : ℝ) :
    killedShot H d (Limit.select L (intensity α)) (strength p u) t x =
      mean L * ∫ r in Ioo 0 t, readK H d t x (reaction p (Function.uncurry u)) r := by
  have : SigmaFinite baseTime := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have : IsFiniteMeasure (lawMarks L) := marks_finite L
  let b := reaction p (Function.uncurry u)
  let K := fun z : Point => (killed H d (t-z.1) x z.2.1 * b (z.1,z.2.1)) * max z.2.2 0
  have mh := (open_side side).measurableSet
  have hb := Group15V2.Halfline.reaction_meas p hm
  have hK : Measurable K :=
    ((km mh d (u:=fun z : Point => t-z.1) (x:=fun _ => x) (y:=fun z => z.2.1)
      (by fun_prop) measurable_const (by fun_prop)).mul
      (hb.comp (f:=fun z : Point => ((z.1:ℝ),z.2.1)) (by fun_prop))).mul (measurable_snd.snd.max measurable_const)
  have h := reaction_slices p side t x hm
  have he := NNReal.isEmbedding_coe.measurableEmbedding (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have heq : ∀ᵐ r ∂baseTime.restrict (timeSlice t),
      Integrable (fun z => K (r,z)) (volume.prod (lawMarks L)) ∧
      (∫ z, K (r,z) ∂volume.prod (lawMarks L)) = readK H d t x b r * mean L := by
    have hs : MeasurableSet (timeSlice t) :=
      (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_id).inter
        (measurableSet_lt measurable_coe_nnreal_real (measurable_const (a:=t)))
    filter_upwards [ae_restrict_mem hs] with r hr
    exact inner_mean L (h.space _ ⟨NNReal.coe_pos.mpr hr.1,hr.2⟩)
  have hi : Integrable K ((baseTime.restrict (timeSlice t)).prod (volume.prod (lawMarks L))) := by
    refine (integrable_prod_iff hK.aestronglyMeasurable).mpr ⟨heq.mono fun _ hr => hr.1,?_⟩
    have ht := h.time
    unfold IntegrableOn at ht
    rw [← mapped_time,he.integrable_map_iff] at ht
    have hs : MeasurableSet (timeSlice t) :=
      (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_id).inter
        (measurableSet_lt measurable_coe_nnreal_real (measurable_const (a:=t)))
    apply (ht.mul_const (mean L)).congr
    filter_upwards [heq,ae_restrict_mem hs] with r hr hrt
    have hn (z : ℝ × ℝ) : 0 ≤ K (r,z) :=
      mul_nonneg (mul_nonneg (killed_bounds side (sub_pos.mpr hrt.2) _ _).1
        (reaction_bounds p (Function.uncurry u) _).1) (le_max_right _ _)
    simp only [Real.norm_of_nonneg (hn _)]
    exact hr.2.symm
  rw [killed_past_shot,intensity_time]
  simp_rw [strength,hu,← mul_assoc]
  change (∫ z, K z ∂(baseTime.restrict (timeSlice t)).prod (volume.prod (lawMarks L))) = _
  rw [integral_prod _ hi,integral_congr_ae (heq.mono fun _ hr => hr.2),integral_mul_const,
    ← he.integral_map (readK H d t x b),mapped_time,mul_comm]

#print axioms killed_past_shot
#print axioms killed_shot_mean
end SHEClosed.Actual.Takeover.Halfline
