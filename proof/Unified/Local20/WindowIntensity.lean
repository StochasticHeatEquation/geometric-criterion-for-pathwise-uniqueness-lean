import Unified.Local20.WindowTime

/-! Parabolic change of variables for the actual stable intensity.
The mark unit is h^(3/(2α)). -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Unified.Stable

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

end Unified.Local20.Window

#check Unified.Local20.Window.intensity_map
#print axioms Unified.Local20.Window.mark_map
#print axioms Unified.Local20.Window.time_div
#print axioms Unified.Local20.Window.intensity_map
