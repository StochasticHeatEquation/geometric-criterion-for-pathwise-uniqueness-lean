import CMRecord

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

def unitCell (B : NoiseSet) : PlaneL := (Real.sqrt (volume.real B.carrier))⁻¹ • ind B

theorem unitCell_norm (B : NoiseSet) (hB : 0 < volume.real B.carrier) : ‖unitCell B‖ = 1 := by
  have hn : ‖ind B‖ = Real.sqrt (volume.real B.carrier) := by
    rw [← show ⟪ind B,ind B⟫ = volume.real B.carrier by rw [ind_inner,inter_self],
      real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [unitCell,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hn,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hB).ne']

theorem unitCell_ae (B : NoiseSet) :
    ∀ᵐ z ∂volume, unitCell B z =
      B.carrier.indicator (fun _ => (1:ℝ)) z / Real.sqrt (volume.real B.carrier) := by
  have h : ⇑(ind B) =ᵐ[volume] B.carrier.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_smul (Real.sqrt (volume.real B.carrier))⁻¹ (ind B),h] with z hz he
  rw [unitCell,hz,Pi.smul_apply,smul_eq_mul,he,div_eq_mul_inv,mul_comm]

theorem cell_overlap (B A : NoiseSet) :
    ⟪ind A,unitCell B⟫ = volume.real (A.carrier ∩ B.carrier) / Real.sqrt (volume.real B.carrier) := by
  rw [unitCell,real_inner_smul_right,ind_inner,div_eq_mul_inv,mul_comm]

end DotCM
#print axioms DotCM.unitCell_norm
#print axioms DotCM.unitCell_ae
#print axioms DotCM.cell_overlap
