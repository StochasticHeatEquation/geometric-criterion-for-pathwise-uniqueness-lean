import CMImageCut

/-! Use the closed rectangle from the manuscript. Explicit physical
coordinates, Jacobian, normalized Gaussian coordinate and spatial
fourth-moment scaling. The two endpoints in each dimension are included. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

def normalized : Set Plane :=
  Icc (1/4:ℝ) (1/2) ×ˢ Icc (-1/4:ℝ) (1/4)

def zoom (s h : ℝ≥0) (x : ℝ) (p : Plane) : Plane :=
  ((s:ℝ) + h*p.1,x + Real.sqrt h*p.2)

def physical (s h : ℝ≥0) (x : ℝ) : NoiseSet where
  carrier := Icc ((s:ℝ)+h/4) ((s:ℝ)+h/2) ×ˢ Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4)
  measurable := measurableSet_Icc.prod measurableSet_Icc
  nonnegTime _ hz := le_trans (by positivity) hz.1.1
  finiteVolume := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem physical_image (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) :
    (physical s h x).carrier = zoom s h x '' normalized := by
  have hp : 0 < (h:ℝ) := hh
  have hr := Real.sqrt_pos.mpr hp
  ext p
  constructor
  · intro hz
    rcases hz with ⟨⟨h1,h2⟩,h3,h4⟩
    refine ⟨((p.1-s)/h,(p.2-x)/Real.sqrt h),?_,?_⟩
    · exact ⟨⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩,
        ⟨(le_div_iff₀ hr).mpr (by linarith),(div_le_iff₀ hr).mpr (by linarith)⟩⟩
    · exact Prod.ext (by simp [zoom,mul_div_cancel₀ _ hp.ne'])
        (by simp [zoom,mul_div_cancel₀ _ hr.ne'])
  · rintro ⟨q,⟨⟨a,b⟩,c,d⟩,rfl⟩
    change ((s:ℝ)+h/4 ≤ s+h*q.1 ∧ (s:ℝ)+h*q.1 ≤ s+h/2) ∧
      x-Real.sqrt h/4 ≤ x+Real.sqrt h*q.2 ∧ x+Real.sqrt h*q.2 ≤ x+Real.sqrt h/4
    exact ⟨⟨by linarith [mul_le_mul_of_nonneg_left a hp.le],
      by linarith [mul_le_mul_of_nonneg_left b hp.le]⟩,
      by linarith [mul_le_mul_of_nonneg_left c hr.le],
      by linarith [mul_le_mul_of_nonneg_left d hr.le]⟩

theorem normalized_volume : volume.real normalized = 1/8 := by
  rw [measureReal_def,normalized,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem physical_volume (s h : ℝ≥0) (x : ℝ) :
    volume.real (physical s h x).carrier = (h:ℝ) ^ (3/2:ℝ) * volume.real normalized := by
  have ht : 0 ≤ ((s:ℝ)+h/2) - ((s:ℝ)+h/4) := by linarith [h.coe_nonneg]
  have hx : 0 ≤ (x+Real.sqrt h/4) - (x-Real.sqrt h/4) := by linarith [Real.sqrt_nonneg (h:ℝ)]
  rw [normalized_volume,measureReal_def,physical,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal hx,
    show (3/2:ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg h.coe_nonneg (by norm_num) (by norm_num),Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

theorem physical_bounds (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) :
    0 < volume.real (physical s h x).carrier ∧
    (∀ p ∈ (physical s h x).carrier, (s:ℝ) < p.1) ∧
    (∀ p ∈ (physical s h x).carrier, p.1 ≤ ((s+h:ℝ≥0):ℝ)) := by
  have hp : 0 < (h:ℝ) := hh
  refine ⟨?_,fun p e => ?_,fun p e => ?_⟩
  · rw [physical_volume,normalized_volume]
    positivity
  · exact lt_of_lt_of_le (by linarith) e.1.1
  · exact e.1.2.trans (by rw [NNReal.coe_add]; linarith)

theorem physical_unit (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ) (ω : Ω) :
    (h:ℝ)^(-3/4:ℝ) * W.value (physical s h x) ω / Real.sqrt (volume.real normalized) =
      W.value (physical s h x) ω / Real.sqrt (volume.real (physical s h x).carrier) := by
  have hp : 0 < (h:ℝ) := hh
  have he : Real.sqrt ((h:ℝ)^(3/2:ℝ)) = (h:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    norm_num
  rw [physical_volume,Real.sqrt_mul (by positivity),he,
    show (-3/4:ℝ) = -(3/4) by ring,Real.rpow_neg hp.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def restore (h a x : ℝ) (η : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (h^a) • η.map (fun y => x + Real.sqrt h*y)

def fourth (x : ℝ) (η : Measure ℝ) := ∫ y, |y-x|^4 ∂η

theorem restore_mass {h : ℝ} (hh : 0 < h) (a x : ℝ) (η : Measure ℝ) :
    (restore h a x η).real univ = h^a * η.real univ := by
  rw [restore,measureReal_def,Measure.smul_apply,Measure.map_apply
    (show Measurable (fun y : ℝ => x + Real.sqrt h*y) by fun_prop) MeasurableSet.univ,
    preimage_univ,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] <;> rfl

theorem restore_fourth {h : ℝ} (hh : 0 < h) (a x : ℝ) (η : Measure ℝ) :
    fourth x (restore h a x η) = h^a * (h^2 * fourth 0 η) := by
  let f := fun y : ℝ => x + Real.sqrt h*y
  have hm : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
  have hg : Measurable (fun y : ℝ => |y-x|^4) := (continuous_abs.measurable.comp (measurable_id.sub_const _)).pow_const _
  unfold fourth restore
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [f,add_sub_cancel_left,sub_zero,abs_mul,abs_of_nonneg (Real.sqrt_nonneg h),
    mul_pow,show Real.sqrt h^4 = h^2 by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt hh.le]]

theorem restore_bounds {h δ A B : ℝ} (hh : 0 < h) (hd : 0 < δ) (hb : 0 ≤ B)
    (a x : ℝ) (η : Measure ℝ) (hm : δ ≤ η.real univ) (hm' : η.real univ ≤ A)
    (hj : fourth 0 η ≤ B) :
    let ν := restore h a x η
    0 < ν.real univ ∧ h^a * δ ≤ ν.real univ ∧ ν.real univ ≤ h^a * A ∧
      (ν.real univ)⁻¹ * fourth x ν ≤ (B/δ)*h^2 := by
  intro ν
  have ht := Real.rpow_pos_of_pos hh a
  have hp := hd.trans_le hm
  unfold ν
  rw [restore_mass hh,restore_fourth hh]
  refine ⟨mul_pos ht hp,mul_le_mul_of_nonneg_left hm ht.le,mul_le_mul_of_nonneg_left hm' ht.le,?_⟩
  rw [inv_mul_le_iff₀ (mul_pos ht hp)]
  calc
    _ ≤ h^a * (h^2 * B) := by gcongr
    _ = h^a * δ * (B/δ*h^2) := by field_simp
    _ ≤ _ := by gcongr

end DotCM.Mix
#check @DotCM.Mix.physical_image
#print axioms DotCM.Mix.physical_image
#check @DotCM.Mix.normalized_volume
#print axioms DotCM.Mix.normalized_volume
#check @DotCM.Mix.physical_volume
#print axioms DotCM.Mix.physical_volume
#check @DotCM.Mix.physical_bounds
#print axioms DotCM.Mix.physical_bounds
#check @DotCM.Mix.physical_unit
#print axioms DotCM.Mix.physical_unit
#check @DotCM.Mix.restore_mass
#print axioms DotCM.Mix.restore_mass
#check @DotCM.Mix.restore_fourth
#print axioms DotCM.Mix.restore_fourth
#check @DotCM.Mix.restore_bounds
#print axioms DotCM.Mix.restore_bounds
