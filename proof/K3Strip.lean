import K3FromStrip
import Unified.RenewMild
import Unified.Theory05.TiltedConvolutionKernel


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]


open Unified.Local16 Theory05.Walsh
open scoped Unified.Conv
abbrev XY := ℝ × ℝ
def rate (f : AbsorptionSign.Test) (δ : ℝ≥0) (s : ℝ≥0) (_ : Ω) (y : ℝ) :=
  if s ∈ Ioc 0 δ then f y / (δ:ℝ) else 0

theorem coord (hu : Paths.PredictableField F.predictable u)
    (f : AbsorptionSign.Test) (δ T : ℝ≥0) (w : Ω) (γ : ℝ)
    (hi : Integrable (Theory05.Walsh.Shift.Vector.product
      (Tail.window 0 T (Conv.integrand T γ u)) (control f δ) w) (Theory05.Walsh.slab T)) :
    ∀ᵐ p ∂Clock.spaceTime T, ((Real.sqrt 2 • ∫ z, Theory05.Walsh.Shift.Vector.product
      (Tail.window 0 T (Conv.integrand T γ u)) (control f δ) w z ∂Theory05.Walsh.slab T : Conv.Space) p)
      = -sink γ (rate f δ) u w p.1 p.2 := by
  let G := Theory05.Walsh.Shift.Vector.product
      (Tail.window 0 T (Conv.integrand T γ u)) (control f δ) w
  let a := fun q : XY => if q.1.toNNReal ∈ Ioc 0 T then
    control f δ q.1.toNNReal w q.2 * (u q.1.toNNReal w q.2 : ℝ)^γ else 0
  have mu : Measurable (fun q : XY => (u q.1.toNNReal w q.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((SHEClosed.Weighted.field_measurable F hu).comp
      (measurable_const.prodMk measurable_id))
  have h : Paths.PredictableField F.predictable (fun _ _ _ => (0:ℝ≥0)) := by
    unfold Paths.PredictableField
    exact measurable_const
  have k : Tail.Pred F (control f δ) :=
    Theory05.Walsh.kernel_pred f.continuous.neg.measurable h 1 1 δ
  have mc : Measurable (fun q : XY => control f δ q.1.toNNReal w q.2) :=
    k.meas.comp (measurable_const.prodMk measurable_id)
  have ma : Measurable a := Measurable.ite
    ((measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc)
    (mc.mul (mu.pow_const _)) measurable_const
  let R := fun z : XY × XY => Volterra.kernel T z.2 z.1 * a z.1
  have mr : Measurable R :=
    ((Volterra.meas T).comp (measurable_snd.prodMk measurable_fst)).mul (ma.comp measurable_fst)
  have he (q : XY) : (fun p => R (q,p)) =ᵐ[volume] G q := by
    have e : G q = a q • Conv.atom T q.1.toNNReal q.2 := by
      simp only [G,Theory05.Walsh.Shift.Vector.product,readAt,Tail.window,Conv.integrand,a]
      split <;> simp [smul_smul]
    rw [e]
    by_cases hq : 0 < q.1
    · filter_upwards [Lp.coeFn_smul (a q) (Conv.atom T q.1.toNNReal q.2),
        Theory05.Walsh.Shift.Convolution.atom_kernel T q hq] with p h₁ h₂
      simp only [h₁,Pi.smul_apply,h₂,R,smul_eq_mul,mul_comm]
    have hz : a q = 0 := if_neg (fun h => hq (Real.toNNReal_pos.mp h.1))
    simp only [R,hz,mul_zero,zero_smul]
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure XY)).symm
  haveI : SFinite (Theory05.Walsh.slab T) := by unfold Theory05.Walsh.slab; infer_instance
  have hi' : ∀ᵐ p ∂(volume : Measure XY), Integrable (fun q => R (q,p)) (Theory05.Walsh.slab T) := by
    rw [← Measure.restrict_univ (μ:=volume),← iUnion_spanningSets (volume : Measure XY),
      ae_restrict_iUnion_iff]
    intro n
    exact (Parametric.integrable_restrict hi mr he (measurableSet_spanningSets _ n)
      (measure_spanningSets_lt_top _ n)).prod_left_ae
  have ht : ∀ᵐ p ∂Clock.spaceTime T, p.1 < (T:ℝ) := by
    rw [Clock.spaceTime,← restrict_Ioo_eq_restrict_Ioc]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono (fun _ h => h.2)
  rw [Conv.spaceTime_eq] at ht ⊢
  filter_upwards [ht,ae_restrict_of_ae hi', ae_restrict_of_ae (Parametric.integral_ae hi mr he),
    ae_restrict_of_ae (Lp.coeFn_smul (Real.sqrt 2) (∫ z, G z ∂Theory05.Walsh.slab T))] with p pt hp ep sp
  change (Real.sqrt 2 • (∫ z, G z ∂Theory05.Walsh.slab T) : Conv.Space) p = _
  change _ = (∫ z, G z ∂Theory05.Walsh.slab T : Conv.Space) p at ep
  rw [sp,Pi.smul_apply,smul_eq_mul,← ep]
  unfold Theory05.Walsh.slab at hp ⊢
  rw [integral_prod _ hp]
  have e : ∀ᵐ v ∂volume.restrict (Ioc (0:ℝ) T),
      Real.sqrt 2 * (∫ y, R ((v,y),p)) =
      (Ioo (0:ℝ) p.1).indicator (fun v => -(∫ y, heatKernel (p.1-v) (p.2-y) *
        (rate f δ v.toNNReal w y * (u v.toNNReal w y : ℝ)^γ))) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have vv : v.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hv.1,
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hv.1.le]; exact hv.2)⟩
    rw [← integral_const_mul]
    by_cases hvp : v ∈ Ioo 0 p.1
    · rw [indicator_of_mem hvp,← integral_neg]
      apply integral_congr_ae
      filter_upwards with y
      simp only [R,Volterra.kernel,pt,ite_true,convolutionKernel,a,vv,hvp.1,hvp.2,and_self]
      by_cases hδ : v.toNNReal ∈ Ioc 0 δ
      · rw [rate,if_pos hδ,show f y / (δ:ℝ) = -(Real.sqrt 2 * control f δ v.toNNReal w y) by rw [sign f hδ,neg_neg]]
        ring
      simp [rate,hδ,control,kernel,timeWindow]
    simp [R,Volterra.kernel,pt,convolutionKernel,show ¬(0 < v ∧ v < p.1) from hvp,hvp]
  rw [← integral_const_mul,integral_congr_ae e,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr
      (show Ioo 0 p.1 ⊆ Ioc (0:ℝ) T from fun _ h => ⟨h.1,(h.2.trans pt).le⟩),
    integral_neg,restrict_Ioo_eq_restrict_Ioc,Group13.Absorbing.sink]

#print axioms coord
end SHEUnified.K3.White
