import CMPhysicalMark

/-! Exact edit intensity, independent of the label and the scale. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

open Unified.Local17.Zoom.Jump (markUnit mark_unit_pos mark_map)
variable {s h : ℝ≥0} {x d : ℝ}

theorem clock_volume (s h : ℝ≥0) :
    ((volume : Measure ℝ).comap NNReal.toReal) (calendar s h) = ENNReal.ofReal (h/4:ℝ) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have e : NNReal.toReal '' calendar s h = Icc ((s+h/4:ℝ≥0):ℝ) ((s+h/2:ℝ≥0):ℝ) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hy
      exact ⟨⟨y,(s+h/4:ℝ≥0).val_nonneg.trans hy.1⟩,hy,rfl⟩
  rw [he.comap_apply,e,Real.volume_Icc]
  congr 1
  push_cast
  ring

theorem location_volume (h : ℝ≥0) (x : ℝ) :
    volume (location h x) = ENNReal.ofReal (Real.sqrt h / 2) := by
  rw [location,Real.volume_Icc]
  congr 1
  ring

theorem scaled_interval (hd : 0 < d) (hc : 1 < c) :
    marks a (interval d c) =
      ENNReal.ofReal (d^(-a.val)) * ENNReal.ofReal (massUnit a c) := by
  have e := congrArg (fun μ : Measure ℝ => μ univ) (mark_restrict a hd c)
  change Measure.map _ _ univ = _ at e
  simp only [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ => z/d)) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,smul_apply,smul_eq_mul] at e
  rw [e,band_mass a hc.le]

theorem physical_rate (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    (intensity a).real (actualBand a s hh x hc).carrier = massUnit a c / 8 := by
  have j := Unified.Local17.Zoom.Jump.jacobian a hh
  have hd := mark_unit_pos a hh
  rw [Measure.real,actualBand,intensity_rectangle,clock_volume,location_volume,scaled_interval a hd hc,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (mass_pos a hc).le]
  calc
    _ = ((h:ℝ) * (Real.sqrt h * (markUnit a h)^(-a.val))) * massUnit a c / 8 := by ring
    _ = _ := by rw [j,one_mul]

end DotCM.Gate
#check @DotCM.Gate.clock_volume
#print axioms DotCM.Gate.clock_volume
#check @DotCM.Gate.location_volume
#print axioms DotCM.Gate.location_volume
#check @DotCM.Gate.scaled_interval
#print axioms DotCM.Gate.scaled_interval
#check @DotCM.Gate.physical_rate
#print axioms DotCM.Gate.physical_rate
