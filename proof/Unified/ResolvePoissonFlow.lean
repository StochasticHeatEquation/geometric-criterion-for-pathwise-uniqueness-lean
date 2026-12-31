import Unified.ResolvePoissonBound
import Unified.ResolveFlowHeat
import Unified.Compensator

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

open Stable Mild

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {r γ : ℝ} {u : Paths.Field Ω} {f : Probe}
  {ξ : Ω → State} {X : Paths.Process Ω}

def flowMark (γ : ℝ) (u : Paths.Field Ω) (f : Probe) (r : ℝ) (T : ℝ≥0) :=
  timeMarkField γ u (onTime T (fun s => (f.flow (r-s)).f))

omit m in
theorem flowMark_nonneg (γ : ℝ) (u : Paths.Field Ω) (f : Probe) (r : ℝ) (T : ℝ≥0) (z) :
    0 ≤ flowMark γ u f r T z := by
  unfold flowMark timeMarkField onTime
  exact mul_nonneg (mul_nonneg (indicator_nonneg (fun s _ => (f.flow _).pos _) _)
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (le_max_right ..)

omit m in
theorem flowMark_cut (γ : ℝ) (u : Paths.Field Ω) (f : Probe) (r : ℝ) (ht : t ≤ T) :
    flowMark γ u f r T - (futureSet t univ).indicator (flowMark γ u f r T) =
      flowMark γ u f r t := by
  ext z
  by_cases hz : t < z.2.1
  · have hs : z ∈ futureSet t univ := ⟨hz,mem_univ _⟩
    simp [hs,flowMark,timeMarkField,onTime,hz.not_ge]
  have hs : z ∉ futureSet t univ := fun h => hz h.1
  simp only [Pi.sub_apply,indicator_of_notMem hs,sub_zero,flowMark,timeMarkField,onTime]
  have hle := not_lt.mp hz
  simp [indicator,hle,hle.trans ht]

theorem flowMark_area (hi : Compensated D (flowMark γ u f r T) I) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Laplace.area a (flowMark γ u f r T) t ω =
      ∫ s in Ioc 0 t, price u a.val (a.val * γ) f r s ω
        ∂((volume : Measure ℝ).comap NNReal.toReal) := by
  let g := flowMark γ u f r T
  have hn : ∀ z, 0 ≤ g z := flowMark_nonneg γ u f r T
  have htime : Laplace.before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [Laplace.before,hpos]
  filter_upwards [hi.localCost t] with ω hw
  have hp : Measurable Laplace.psi := by unfold Laplace.psi; fun_prop
  have hf : IntegrableOn (fun p => Laplace.psi (g (ω,p))) (Laplace.before t) (intensity a) :=
    ⟨(hp.comp (hi.predictable.measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (lt_of_le_of_lt
        (lintegral_mono (fun p => Laplace.psi_cost (hn (ω,p)))) hw)⟩
  unfold IntegrableOn at hf
  rw [Measure.restrict_congr_set htime,intensity,← Measure.restrict_prod_eq_prod_univ] at hf
  rw [Laplace.area,Measure.restrict_congr_set htime,intensity,← Measure.restrict_prod_eq_prod_univ]
  erw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with s hs hs'
  rw [integral_prod _ hs,price]
  apply integral_congr_ae
  filter_upwards with x
  let b := (f.flow (r-s)).f x
  let v := (u s ω x : ℝ)
  have hb : 0 ≤ b := (f.flow _).pos _
  have hv : 0 ≤ v := NNReal.coe_nonneg _
  have hz : ∀ᵐ z ∂marks a, 0 < z := by
    rw [ae_iff,show {z : ℝ | ¬ 0 < z} = Iic 0 by ext; simp,marks_nonpositive]
  have hst : s ∈ Ioc 0 T := ⟨hs'.1,hs'.2.trans ht⟩
  calc
    _ = ∫ z, Laplace.psi ((b * v^γ)*z) ∂marks a := by
      apply integral_congr_ae
      filter_upwards [hz] with z hz'
      simp only [g,flowMark,timeMarkField,onTime,indicator_of_mem hst,max_eq_left hz'.le,b,v]
    _ = (b * v^γ)^a.val := (laplace_compensator a (mul_nonneg hb (Real.rpow_nonneg hv _))).2
    _ = _ := by rw [Real.mul_rpow hb (Real.rpow_nonneg hv _),← Real.rpow_mul hv,mul_comm γ]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem flowMark_terminal (h : Shift.JumpStart D γ ξ X u) (f : Probe) (hT : (T:ℝ) < r) :
    ∃ I, Compensated D (flowMark γ u f r T) I ∧
      ∀ᵐ ω ∂P, Gaussian.pair (X T ω) (f.flow (r-T)).f = Gaussian.pair (ξ ω) (f.flow r).f +
        I T ω := by
  obtain ⟨I,hi,he⟩ := h.1.terminal T _ (f.flow (r-T)).int
  rw [f.flow_backward hT] at hi
  simp_rw [f.flow_heat hT] at he
  exact ⟨I,hi,he⟩

theorem flowMark_pair (h : Shift.JumpStart D γ ξ X u) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Gaussian.pair (X t ω) (f.flow (r-t)).f = Gaussian.pair (ξ ω) (f.flow r).f +
      I t ω := by
  obtain ⟨J,hj,he⟩ := flowMark_terminal h f ((NNReal.coe_le_coe.mpr ht).trans_lt hT)
  have hk := hi.sub (hi.after t)
  rw [flowMark_cut γ u f r ht] at hk
  filter_upwards [he,hj.unique hk] with ω hw hx
  simpa only [hx t,Pi.sub_apply,min_self,sub_self,sub_zero] using hw

end Unified.Resolve
