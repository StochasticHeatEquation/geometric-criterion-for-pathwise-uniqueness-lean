import CMCell
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact image density, first on the fresh real coordinate and then on
the full white record. This strengthens absolute continuity and fixes the
sign of the log likelihood at the image coordinate. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

def tilt (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (x-1/2))

theorem tilt_meas : Measurable tilt :=
  (measurable_id.sub_const _).exp.ennreal_ofReal

theorem normal_tilt : normal.map (fun x => x+1) = normal.withDensity tilt := by
  unfold normal
  rw [gaussianReal_map_add_const,zero_add,
    gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) tilt_meas]
  congr 1
  funext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,tilt,← ENNReal.ofReal_mul
    (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
  congr 3 <;> ring

omit [IsProbabilityMeasure P] in
theorem push_density {A : Type*} [MeasurableSpace A] {X : Ω → A} (hx : Measurable X)
    {w : Ω → ℝ≥0∞} {f : A → ℝ≥0∞} (hf : Measurable f) (he : w =ᵐ[P] f ∘ X) :
    (P.withDensity w).map X = (P.map X).withDensity f := by
  rw [withDensity_congr_ae he]
  ext S hS
  rw [Measure.map_apply hx hS,withDensity_apply _ (hx hS),withDensity_apply _ hS,
    ← lintegral_indicator hS,lintegral_map (hf.indicator hS) hx,
    ← lintegral_indicator (hx hS)]
  apply lintegral_congr
  intro x
  by_cases h : X x ∈ S <;> simp [indicator,h]

theorem product_shift :
    (P.prod normal).map (Prod.map id (fun x : ℝ => x+1)) =
      (P.prod normal).withDensity (fun z => tilt z.2) := by
  rw [← Measure.map_prod_map P normal measurable_id (show Measurable (fun x : ℝ => x+1) by fun_prop),
    Measure.map_id,normal_tilt,prod_withDensity_right tilt_meas]

def unitCoord (B : NoiseSet) (w : NoiseRecord) : ℝ :=
  w B / Real.sqrt (volume.real B.carrier)

theorem unit_meas (B : NoiseSet) : Measurable (unitCoord B) :=
  (measurable_pi_apply B).div_const _

theorem unit_add (B : NoiseSet) (hB : 0 < volume.real B.carrier) (w : NoiseRecord) :
    unitCoord B (translate (unitCell B) w) = unitCoord B w + 1 := by
  have h := (Real.sqrt_pos.mpr hB).ne'
  rw [unitCoord,unitCoord,translate,cell_overlap,inter_self,add_div,div_div,
    ← pow_two,Real.sq_sqrt hB.le,div_self hB.ne']

theorem record_image (B : NoiseSet) (hB : 0 < volume.real B.carrier) :
    (P.map (totalWhite W)).map (translate (unitCell B)) =
      (P.map (totalWhite W)).withDensity (tilt ∘ unitCoord B) := by
  let r := Real.sqrt (volume.real B.carrier)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hB
  have hr := PathSpace.white_meas W
  have hl : GridLaw P (Limit.white W) := raw_grid_law W
  let Z : RandomL P := r⁻¹ • generatedWhite hr hl B
  have hz : (unitCell B,Z) ∈ graphSpace hr hl :=
    (graphSpace hr hl).smul_mem r⁻¹ (white_graph hr hl B)
  let X := replaceLine hr hl (unitCell B) Z
  have hX : Measurable X := measurable_replaceLine hr hl _ _
  have hL : (P.prod normal).map X = P.map (totalWhite W) :=
    line_law W hr hl (Or.inr (unitCell_norm B hB)) hz
  have he : ⟪ind B,unitCell B⟫ = r := by
    rw [cell_overlap,inter_self]
    exact (div_eq_iff hr0.ne').mpr (by simpa [r,← pow_two] using (Real.sq_sqrt hB.le).symm)
  have hcell : ∀ᵐ z ∂P.prod normal, X z B = r * z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Lp.coeFn_smul r⁻¹ (generatedWhite hr hl B))] with z h
    simp only [X,replaceLine,he,Z,h,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr0.ne',
      sub_self,zero_add]
  let S := Prod.map (id : Ω → Ω) (fun x : ℝ => x+1)
  have hs : Measurable S := measurable_id.prodMap (measurable_id.add_const _)
  have hcomm : translate (unitCell B) ∘ X = X ∘ S := by
    funext z A
    simp only [Function.comp_apply,X,S,Prod.map,translate,replaceLine,id]
    ring
  rw [← hL,Measure.map_map (measurable_translate _) hX,hcomm,← Measure.map_map hX hs,
    show (P.prod normal).map S = _ from product_shift (P:=P)]
  apply push_density hX (tilt_meas.comp (unit_meas B))
  filter_upwards [hcell] with z ez
  change tilt z.2 = tilt (X z B / r)
  rw [ez,mul_div_cancel_left₀ _ hr0.ne']

end DotCM.Mix
#check @DotCM.Mix.tilt_meas
#print axioms DotCM.Mix.tilt_meas
#check @DotCM.Mix.normal_tilt
#print axioms DotCM.Mix.normal_tilt
#check @DotCM.Mix.push_density
#print axioms DotCM.Mix.push_density
#check @DotCM.Mix.product_shift
#print axioms DotCM.Mix.product_shift
#check @DotCM.Mix.unit_meas
#print axioms DotCM.Mix.unit_meas
#check @DotCM.Mix.unit_add
#print axioms DotCM.Mix.unit_add
#check @DotCM.Mix.record_image
#print axioms DotCM.Mix.record_image
