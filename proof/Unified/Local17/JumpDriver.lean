import Unified.Local17.TimeChange
import Unified.ConvStableLinear

/-! Isolated reuse of g20 44989ba16 WindowIntensity, WindowDriver and
WindowIntegral. Keep only deterministic dilation, on all nonnegative times.
The filtration is the same changed F hT as for Gaussian noise. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


variable {a : Index} {x : ℝ} {g : Ω × Point → ℝ} {h : ℝ≥0}

theorem map_div {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z => z/r) volume = ENNReal.ofReal r • volume := by
  simp only [div_eq_mul_inv]
  rw [Real.map_volume_mul_right (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem mark_map (a : Index) {r : ℝ} (hr : 0 < r) :
    (marks a).map (fun z => z/r) = ENNReal.ofReal (r ^ (-a.val)) • marks a := by
  have m : Measurable (fun z => z/r) := by fun_prop
  have hq : (volume.restrict (Ioi (0:ℝ))).map (fun z => z/r) =
      ENNReal.ofReal r • volume.restrict (Ioi (0:ℝ)) := by
    have he : (fun z => z/r) ⁻¹' Ioi (0:ℝ) = Ioi (0:ℝ) := by
      ext z
      simp [div_pos_iff_of_pos_right hr]
    conv_lhs => rw [← he,← Measure.restrict_map m measurableSet_Ioi]
    rw [map_div hr,Measure.restrict_smul]
  ext A hA
  rw [Measure.map_apply m hA,smul_apply,smul_eq_mul,marks,
    withDensity_apply _ (m hA),withDensity_apply _ hA]
  have hmd : Measurable (fun y => ENNReal.ofReal (Stable.density a (r*y))) :=
    ((measurable_density a).comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have he := setLIntegral_map (μ := volume.restrict (Ioi (0:ℝ))) hA hmd m
  simp only [mul_div_cancel₀ _ hr.ne'] at he
  rw [← he,hq,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  have hp : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))).restrict A,
      ENNReal.ofReal (Stable.density a (r*y)) =
        ENNReal.ofReal (r ^ (-1-a.val)) * ENNReal.ofReal (Stable.density a y) := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with y hy
    rw [← ENNReal.ofReal_mul (by positivity),Stable.density,Stable.density,
      Real.mul_rpow hr.le (le_of_lt hy)]
    ring_nf
  rw [lintegral_congr_ae hp,lintegral_const_mul _ (measurable_density a).ennreal_ofReal,
    ← mul_assoc,← ENNReal.ofReal_mul hr.le,show r * r^(-1-a.val) = r^(-a.val) by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring]

theorem time_div {h : ℝ≥0} (hh : 0 < h) :
    ((volume : Measure ℝ).comap NNReal.toReal).map (fun t => t/h) =
      ENNReal.ofReal (h:ℝ) • (volume : Measure ℝ).comap NNReal.toReal := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : (0:ℝ) < h := hh
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA,smul_apply,smul_eq_mul,he.comap_apply,he.comap_apply]
  have hi : NNReal.toReal '' ((fun t => t/h) ⁻¹' A) =
      (fun z : ℝ => z/h) ⁻¹' (NNReal.toReal '' A) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t/h,ht,NNReal.coe_div ..⟩
    · rintro ⟨t,ht,hz⟩
      change (t:ℝ) = z/h at hz
      refine ⟨t*h,?_,by rw [NNReal.coe_mul,hz,div_mul_cancel₀ _ hp.ne']⟩
      simpa [hh.ne'] using ht
  rw [hi,← Measure.map_apply (by fun_prop) (he.measurableSet_image.mpr hA),map_div hp,smul_apply,smul_eq_mul]

def markUnit (a : Index) (h : ℝ≥0) := (h:ℝ) ^ (3/(2*a.val))

def rescale (a : Index) (h : ℝ≥0) (x : ℝ) : Point → Point :=
  Prod.map (fun t => t/h) (Prod.map (fun y => (y-x)/Real.sqrt h) (fun z => z/markUnit a h))

theorem rescale_meas (a : Index) (h : ℝ≥0) (x : ℝ) : Measurable (rescale a h x) := by
  unfold rescale
  fun_prop

theorem mark_unit_pos (a : Index) {h : ℝ≥0} (hh : 0 < h) : 0 < markUnit a h :=
  Real.rpow_pos_of_pos (show (0:ℝ) < h from hh) _

theorem jacobian (a : Index) {h : ℝ≥0} (hh : 0 < h) :
    (h:ℝ) * (Real.sqrt h * (markUnit a h)^(-a.val)) = 1 := by
  have hp : (0:ℝ) < h := hh
  have ha := zero_lt_one.trans a.property.1
  rw [markUnit,← Real.rpow_mul hp.le,Real.sqrt_eq_rpow,← Real.rpow_add hp]
  nth_rw 1 [← Real.rpow_one (h:ℝ)]
  rw [← Real.rpow_add hp,show (1:ℝ) + (1/2 + 3/(2*a.val)* -a.val) = 0 by field_simp; ring,
    Real.rpow_zero]

theorem intensity_map (a : Index) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) :
    (intensity a).map (rescale a h x) = intensity a := by
  have hp : (0:ℝ) < h := hh
  have hy : Measure.map (fun y => (y-x)/Real.sqrt h) volume =
      ENNReal.ofReal (Real.sqrt h) • volume := by
    rw [show (fun y => (y-x)/Real.sqrt h) = (fun z => z/Real.sqrt h) ∘ (-x+·) from
      funext fun y => by simp [sub_eq_add_neg,add_comm],← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_add_left volume (-x)).map_eq,map_div (Real.sqrt_pos.mpr hp)]
  rw [intensity,rescale,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),time_div hh,hy,
    mark_map a (mark_unit_pos a hh),Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.prod_smul_right,Measure.prod_smul_right,
    smul_smul,smul_smul,mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hp.le,jacobian a hh,ENNReal.ofReal_one,one_smul]

theorem intensity_preimage (hh : 0 < h) (x : ℝ) {A : Set Point} (hA : MeasurableSet A) :
    intensity a (rescale a h x ⁻¹' A) = intensity a A := by
  rw [← Measure.map_apply (rescale_meas _ _ _) hA,intensity_map a hh]

def pull (hh : 0 < h) (x : ℝ) (A : Stable.Window a) : Stable.Window a where
  carrier := rescale a h x ⁻¹' A.carrier
  measurable := rescale_meas _ _ _ A.measurable
  finite := by rw [intensity_preimage hh x A.measurable]; exact A.finite

variable [IsProbabilityMeasure P]
def scaledPRM (D : MarkedPRM a P F) (hh : 0 < h) (x : ℝ) :
    MarkedPRM a P (changed F hh) where
  N ω := (D.N ω).map (rescale a h x)
  eval A hA := by
    simp only [Measure.map_apply (rescale_meas _ _ _) hA]
    exact D.eval _ (rescale_meas _ _ _ hA)
  count A := D.count (pull hh x A)
  measurable A := D.measurable _
  version A := by
    simp only [Measure.map_apply (rescale_meas _ _ _) A.measurable]
    exact D.version (pull hh x A)
  law A := by
    rw [D.law]
    simp only [pull,intensity_preimage hh x A.measurable]
  disjoint n A hd := D.disjoint n (fun i => pull hh x (A i))
    (fun _ _ hij => (hd hij).preimage _)
  past s A hs := by
    apply D.past (h * s)
    intro p hp
    have hy : p.1 / h ≤ s := hs _ hp
    rw [div_le_iff₀ hh,mul_comm] at hy
    exact hy
  future s := by
    refine indep_of_indep_of_le (D.future (h*s)) le_rfl (iSup_le fun A => ?_)
    have hx : ∀ p ∈ (pull hh x A.val).carrier, h*s < p.1 := by
      intro p hp
      have hy : s < p.1 / h := A.property _ hp
      rw [lt_div_iff₀ hh,mul_comm] at hy
      exact hy
    exact le_iSup (fun B : {B : Stable.Window a // ∀ p ∈ B.carrier, h*s < p.1} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨_,hx⟩

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.map_div
#print axioms Unified.Local17.Zoom.Jump.map_div
#check Unified.Local17.Zoom.Jump.mark_map
#print axioms Unified.Local17.Zoom.Jump.mark_map
#check Unified.Local17.Zoom.Jump.time_div
#print axioms Unified.Local17.Zoom.Jump.time_div
#check Unified.Local17.Zoom.Jump.markUnit
#print axioms Unified.Local17.Zoom.Jump.markUnit
#check Unified.Local17.Zoom.Jump.rescale
#print axioms Unified.Local17.Zoom.Jump.rescale
#check Unified.Local17.Zoom.Jump.rescale_meas
#print axioms Unified.Local17.Zoom.Jump.rescale_meas
#check Unified.Local17.Zoom.Jump.mark_unit_pos
#print axioms Unified.Local17.Zoom.Jump.mark_unit_pos
#check Unified.Local17.Zoom.Jump.jacobian
#print axioms Unified.Local17.Zoom.Jump.jacobian
#check Unified.Local17.Zoom.Jump.intensity_map
#print axioms Unified.Local17.Zoom.Jump.intensity_map
#check Unified.Local17.Zoom.Jump.intensity_preimage
#print axioms Unified.Local17.Zoom.Jump.intensity_preimage
#check Unified.Local17.Zoom.Jump.pull
#print axioms Unified.Local17.Zoom.Jump.pull
#check Unified.Local17.Zoom.Jump.scaledPRM
#print axioms Unified.Local17.Zoom.Jump.scaledPRM
