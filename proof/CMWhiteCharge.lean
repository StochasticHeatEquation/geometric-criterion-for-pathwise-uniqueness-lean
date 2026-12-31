import CMGaussianEquation
import CMSourceGain

/-! Normalized Gaussian forcing. The reference distribution is
uniform on the closed rectangle of area 1/8. The measure kernel has
density sqrt 2 / sqrt(1/8) = 4 times the regularized response. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Actual.Limit (Plane)
open Unified
namespace DotCM.Mix
open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active)
variable {Ω : Type*} [MeasurableSpace Ω] {ξ γ : ℝ} {v : Ω × Z → ℝ}

def stamp (z : Plane) : Z := (z.1.toNNReal,z.2)

theorem stamp_meas : Measurable stamp :=
  (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd

def area : Measure Z := (volume.restrict normalized).map stamp

theorem area_mass : area univ = 1/8 := by
  rw [area,Measure.map_apply stamp_meas MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,normalized,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  norm_num [← ENNReal.ofReal_mul]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

instance area_finite : IsFiniteMeasure area := ⟨by rw [area_mass]; finiteness⟩

def boxLaw : Measure Z := (8:ℝ≥0∞) • area

instance box_prob : IsProbabilityMeasure boxLaw := by
  refine ⟨?_⟩
  rw [boxLaw,smul_apply,smul_eq_mul,area_mass,one_div,ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

theorem area_box : ∀ᵐ z ∂area, sourceBox z := by
  rw [area]
  have ms : MeasurableSet {z : Z | sourceBox z} :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
  apply (ae_map_iff stamp_meas.aemeasurable ms).mpr
  · filter_upwards [ae_restrict_mem (show MeasurableSet normalized from
      measurableSet_Icc.prod measurableSet_Icc)] with z hz
    have ht : 0 < z.1 := lt_of_lt_of_le (by norm_num) hz.1.1
    change (z.1.toNNReal ∈ Ioc (0:ℝ≥0) 1 ∧ |z.2| ≤ 1)
    refine ⟨⟨Real.toNNReal_pos.mpr ht,?_⟩,
      abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
    change z.1.toNNReal ≤ 1
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht.le,NNReal.coe_one]
    linarith [hz.1.2]

theorem gauss_factor : Real.sqrt 2 / Real.sqrt (volume.real normalized) = 4 := by
  rw [normalized_volume,← Real.sqrt_div (by norm_num)]
  norm_num

def whiteCharge (ξ γ : ℝ) (mv : Measurable v) : Kernel Ω Z where
  toFun ω := area.withDensity (fun z => ENNReal.ofReal (4 * active ξ γ (v (ω,z))))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [withDensity_apply _ hE]
    exact Measurable.lintegral_prod_right'
      (ν:=area.restrict E) (f:=fun x => ENNReal.ofReal (4 * active ξ γ (v x)))
      (by unfold active; fun_prop)

theorem white_support (P : Measure Ω) (ξ γ : ℝ) (mv : Measurable v) :
    supportedBox P (whiteCharge ξ γ mv) :=
  ae_of_all _ fun _ => ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp area_box))

end DotCM.Mix
#check @DotCM.Mix.stamp_meas
#print axioms DotCM.Mix.stamp_meas
#check @DotCM.Mix.area_mass
#print axioms DotCM.Mix.area_mass
#check @DotCM.Mix.area_box
#print axioms DotCM.Mix.area_box
#check @DotCM.Mix.gauss_factor
#print axioms DotCM.Mix.gauss_factor
#check @DotCM.Mix.white_support
#print axioms DotCM.Mix.white_support
