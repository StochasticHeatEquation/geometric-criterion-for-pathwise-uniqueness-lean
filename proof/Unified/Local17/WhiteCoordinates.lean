import Unified.Local17.TimeChange
import Unified.Local17.ScaledProbe

/-! The image of a noise set under (s,y) ↦ (Ts,x+√T y) is
a Borel preimage under the inverse coordinate map. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

def coords (T : ℝ≥0) (x : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (fun r : ℝ => r/T) (fun z => (z-x)/Real.sqrt T)

theorem coords_meas (T : ℝ≥0) (x : ℝ) : Measurable (coords T x) :=
  Measurable.prodMap (by fun_prop) (by fun_prop)

theorem coords_volume (hT : 0 < T) (x : ℝ) :
    (volume : Measure (ℝ × ℝ)).map (coords T x) =
      ENNReal.ofReal ((T:ℝ)*Real.sqrt T) • volume := by
  have ht := NNReal.coe_pos.mpr hT
  have tv : (volume : Measure ℝ).map (fun r : ℝ => r/T) = ENNReal.ofReal T • volume := by
    simpa only [sub_zero] using Rescale.affineVolume ht 0
  have sv := Rescale.affineVolume (Real.sqrt_pos.mpr ht) x
  rw [Measure.volume_eq_prod ℝ ℝ,coords,← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    tv,sv,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,ENNReal.ofReal_mul ht.le]

theorem coords_preimage (hT : 0 < T) (x : ℝ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    volume (coords T x ⁻¹' A) = ENNReal.ofReal ((T:ℝ)*Real.sqrt T) * volume A := by
  rw [← Measure.map_apply (coords_meas T x) hA,coords_volume hT,smul_apply,smul_eq_mul]

def window (hT : 0 < T) (x : ℝ) (A : NoiseSet) : NoiseSet where
  carrier := coords T x ⁻¹' A.carrier
  measurable := coords_meas T x A.measurable
  nonnegTime p hp := by
    have h : (0:ℝ) ≤ p.1/T := A.nonnegTime _ hp
    simpa using (le_div_iff₀ (NNReal.coe_pos.mpr hT)).mp h
  finiteVolume := by
    rw [coords_preimage hT x A.measurable]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top A.finiteVolume

theorem window_real (hT : 0 < T) (x : ℝ) (A B : NoiseSet) :
    volume.real ((window hT x A).carrier ∩ (window hT x B).carrier) =
      ((T:ℝ)*Real.sqrt T) * volume.real (A.carrier ∩ B.carrier) := by
  change (volume ((coords T x ⁻¹' A.carrier) ∩ (coords T x ⁻¹' B.carrier))).toReal = _
  rw [← preimage_inter,coords_preimage hT x (A.measurable.inter B.measurable),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

def factor (T : ℝ≥0) := (T:ℝ)^(-(3:ℝ)/4)

theorem factor_sq (hT : 0 < T) :
    factor T ^ 2 * ((T:ℝ)*Real.sqrt T) = 1 := by
  have ht := NNReal.coe_pos.mpr hT
  rw [factor,← Real.rpow_mul_natCast ht.le,Real.sqrt_eq_rpow]
  conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (T:ℝ)]
  rw [← Real.rpow_add ht,← Real.rpow_add ht]
  norm_num

theorem covariance (hT : 0 < T) (x : ℝ) (A B : NoiseSet) :
    factor T ^ 2 * volume.real ((window hT x A).carrier ∩ (window hT x B).carrier) =
      volume.real (A.carrier ∩ B.carrier) := by
  rw [window_real,← mul_assoc,factor_sq hT,one_mul]

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.coords
#print axioms Unified.Local17.Zoom.coords
#check Unified.Local17.Zoom.coords_meas
#print axioms Unified.Local17.Zoom.coords_meas
#check Unified.Local17.Zoom.coords_volume
#print axioms Unified.Local17.Zoom.coords_volume
#check Unified.Local17.Zoom.coords_preimage
#print axioms Unified.Local17.Zoom.coords_preimage
#check Unified.Local17.Zoom.window
#print axioms Unified.Local17.Zoom.window
#check Unified.Local17.Zoom.window_real
#print axioms Unified.Local17.Zoom.window_real
#check Unified.Local17.Zoom.factor
#print axioms Unified.Local17.Zoom.factor
#check Unified.Local17.Zoom.factor_sq
#print axioms Unified.Local17.Zoom.factor_sq
#check Unified.Local17.Zoom.covariance
#print axioms Unified.Local17.Zoom.covariance
