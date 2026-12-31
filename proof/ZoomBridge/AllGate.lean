import Unified.Local17.OrderedWeakKernel
import Unified.Local17.LocalSurvival

/-! A variance chosen after the ratio gives a sharp pullback to Y_128.
Only the ordered local survival input is used for the bad event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical

namespace SHEUnified.ZoomBridge
universe v
variable {a D b δ R α γ : ℝ} {μ ν : FM} {K : Law}

/-- The gap D-a may be arbitrarily small. R is allowed to depend on it. -/
theorem narrow_outside (ha : 0 < a) (had : a < D) (pd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, x ∉ Icc (-R) R →
      heatKernel a x ≤ δ * heatKernel D x := by
  have hd := ha.trans had
  let A := (Real.sqrt (2*Real.pi*a))⁻¹
  let B := (Real.sqrt (2*Real.pi*D))⁻¹
  let q := (D-a)/(2*a*D)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have pq : 0 < q := div_pos (sub_pos.mpr had) (by positivity)
  let r := 1 + (A/(δ*B))/q
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  refine ⟨r,zero_lt_one.trans_le hr,fun x hx => ?_⟩
  have xx : r ≤ x^2 := by
    have h : r < |x| := lt_of_not_ge fun e => hx (abs_le.mp e)
    nlinarith [sq_abs x]
  have small : A/(δ*B) ≤ Real.exp (x^2*q) := by
    refine le_trans ((div_le_iff₀ pq).mp ?_)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    unfold r at xx
    linarith
  have w : A * Real.exp (-(x^2*q)) ≤ δ*B := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
    exact (div_le_iff₀ (by positivity)).mp small
  have split : -x^2/(2*a) = -(x^2*q) + -x^2/(2*D) := by
    unfold q
    field_simp
    ring
  rw [heatKernel,ite_eq_left ha,heatKernel,ite_eq_left hd,split,
    Real.exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

theorem no_mass_moment (ha : 0 < a) (hd : 0 < D)
    (z : (μ : Measure ℝ) (Icc (-R) R) = 0)
    (out : ∀ x : ℝ, x ∉ Icc (-R) R → heatKernel a x ≤ δ * heatKernel D x) :
    Unified.Local17.Physical.moment μ a ≤ δ * Unified.Local17.Physical.moment μ D := by
  have ae : ∀ᵐ x ∂(μ : Measure ℝ), x ∉ Icc (-R) R := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using z
  unfold Unified.Local17.Physical.moment
  rw [← integral_const_mul]
  apply integral_mono_ae (moment_int μ ha) ((moment_int μ hd).const_mul δ)
  filter_upwards [ae] with x hx
  exact out x hx

/-- The same cutoff comparison applies to the variation of an ordered pair. -/
theorem ordered_exterior (ha : 0 < a) (hd : 0 < D)
    (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (eq : (μ : Measure ℝ) (Icc (-R) R) = (ν : Measure ℝ) (Icc (-R) R))
    (out : ∀ x : ℝ, x ∉ Icc (-R) R → heatKernel a x ≤ δ * heatKernel D x) :
    Unified.Local17.Physical.moment (variation μ ν) a ≤ δ * Unified.Local17.Physical.moment (variation μ ν) D := by
  rw [← variation_add_of_order le,Measure.add_apply] at eq
  exact no_mass_moment ha hd
    ((ENNReal.add_left_inj (measure_ne_top _ _)).mp (eq.trans (zero_add _).symm)) out

def outerWidth (b : ℝ) := 1 + 127/b

theorem outerWidth_gt (hb : b ∈ Ioo (0:ℝ) 1) : 128 < outerWidth b := by
  have h : (127:ℝ) < 127 / b := (lt_div_iff₀ hb.1).mpr (by linarith [hb.2])
  unfold outerWidth
  linarith

theorem outerWidth_pull (hb : 0 < b) :
    1-b+b*outerWidth b = 128 := by
  unfold outerWidth
  rw [mul_add,mul_one,mul_div_cancel₀ _ hb.ne']
  ring

theorem pull_mean (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    {S : Type*} [MeasurableSpace S] {p : Measure S} {U : S → FM}
    (mu : Measurable U) (u : p.map U = full K (powerIndex α γ) b μ) :
    Integrable (fun ω => Unified.Local17.Physical.moment (U ω) (outerWidth b)) p ∧
    (∫ ω, Unified.Local17.Physical.moment (U ω) (outerWidth b) ∂p) = b ^ (-powerIndex α γ) * Unified.Local17.Physical.moment μ 128 := by
  have hd := lt_trans (by norm_num : (0:ℝ)<128) (outerWidth_gt hb)
  obtain ⟨_,unit,_⟩ := actual_states actual
  have h := mean_of_unit (actual_scaling actual) (fun ξ => (unit ξ).2.2)
    (fun ξ => (unit ξ).1) (1-b).toNNReal (mul_pos hb.1 hd) μ
  unfold meanAt at h
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),outerWidth_pull hb.1] at h
  have mg := moment_meas hd
  have e : Integrable (fun ξ => Unified.Local17.Physical.moment ξ (outerWidth b)) (full K (powerIndex α γ) b μ) ∧
      (∫ ξ, Unified.Local17.Physical.moment ξ (outerWidth b) ∂full K (powerIndex α γ) b μ) =
        b ^ (-powerIndex α γ) * Unified.Local17.Physical.moment μ 128 := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),
      integrable_map_measure mg.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
      integral_map (focus_meas _ _ _).aemeasurable mg.aestronglyMeasurable]
    simp only [Function.comp_def,focus_probe hb.1 hd,integral_const_mul,h.2]
    exact ⟨h.1.const_mul _,trivial⟩
  rw [← u,integrable_map_measure mg.aestronglyMeasurable mu.aemeasurable,
    integral_map mu.aemeasurable mg.aestronglyMeasurable] at e
  exact e

theorem pulled_difference (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    {p : Measure (FM × FM)}
    (u : p.map Prod.fst = full K (powerIndex α γ) b μ)
    (w : p.map Prod.snd = full K (powerIndex α γ) b ν)
    (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (ord : ∀ᵐ z ∂p, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)) :
    let d := fun z : FM × FM => Unified.Local17.Physical.moment (variation z.1 z.2) (outerWidth b)
    Integrable d p ∧ (∫ z, d z ∂p) = b ^ (-powerIndex α γ) * gap μ ν := by
  obtain ⟨i,ei⟩ := pull_mean actual hb measurable_fst u
  obtain ⟨j,ej⟩ := pull_mean actual hb measurable_snd w
  have hd := lt_trans (by norm_num : (0:ℝ)<128) (outerWidth_gt hb)
  have e : (fun z : FM × FM => Unified.Local17.Physical.moment (variation z.1 z.2) (outerWidth b)) =ᵐ[p]
      fun z => Unified.Local17.Physical.moment z.1 (outerWidth b) - Unified.Local17.Physical.moment z.2 (outerWidth b) :=
    ord.mono fun _ h => ordered_variation h hd
  refine ⟨(i.sub j).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_sub i j,ei,ej,← mul_sub,gap,
    ordered_variation le (by norm_num : (0:ℝ)<128)]

/-- The good event is agreement on a bounded interval. The expected
residual on it can be made arbitrarily small at each fixed b < 1. -/
theorem gate_all (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (surv : localSurvival K (powerIndex α γ) b) :
    survivalGate K (powerIndex α γ) b := by
  let k := powerIndex α γ
  intro η ep
  let B := b ^ (-k)
  have bp : 0 < B := Real.rpow_pos_of_pos hb.1 _
  let δ := η^8/B
  have dp : 0 < δ := by unfold δ; positivity
  have pn : (0:ℝ) < 128 := by norm_num
  have hd := pn.trans (outerWidth_gt hb)
  obtain ⟨R,hr,out⟩ := narrow_outside pn (outerWidth_gt hb) dp
  obtain ⟨C,hc,cp⟩ := surv R hr
  refine ⟨C,hc,?_⟩
  intro μ ν pair ne
  obtain ⟨p,pr,u,w,ord,bad⟩ := cp μ ν pair ne
  refine ⟨p,pr,u,w,ord,agree R,agree_meas R,?_,bad⟩
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have heat := fun ξ => ((actual_states actual).1 ξ).heat b bi
  have i := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd u w pair ord).1
  obtain ⟨j,bound⟩ := pulled_difference actual hb u w pair ord
  let d := fun z : FM × FM => Unified.Local17.Physical.moment (variation z.1 z.2) (outerWidth b)
  have s : (∫ z in agree R, gap z.1 z.2 ∂p) ≤ ∫ z in agree R, δ * d z ∂p := by
    refine integral_mono_ae i.integrableOn (j.const_mul δ).integrableOn ?_
    filter_upwards [ae_restrict_of_ae ord,ae_restrict_mem (agree_meas R)] with z h e
    exact ordered_exterior pn hd h e out
  have t : (∫ z in agree R, d z ∂p) ≤ B * gap μ ν :=
    (setIntegral_le_integral j (ae_of_all _ fun _ => tail_nonneg _ _)).trans_eq bound
  rw [integral_const_mul] at s
  refine s.trans ((mul_le_mul_of_nonneg_left t dp.le).trans_eq ?_)
  rw [← mul_assoc,show δ*B = η^8 from div_mul_cancel₀ _ bp.ne']

theorem smoothing_all (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (surv : localSurvival K (powerIndex α γ) b) :
    Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)) :=
  smoothing_of_gate ⟨hb.1,hb.2.le⟩
    (fun μ => ((actual_states actual).1 μ).heat b ⟨hb.1,hb.2.le⟩) (gate_all actual hb surv)

/-- Only the unscaled, pre-zoom compact-window survival estimate is assumed. -/
theorem smoothing_of_physical {i : Option Unified.Stable.Index}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{v} i γ) (occ : originalSurvival w)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    Smoothing (transition (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b)
      V (modulus Y cost (1/8)) :=
  smoothing_all (ordered_actual.{v} hg) hb (ordered_local_survival hg w occ hb)

end SHEUnified.ZoomBridge
end
#check @SHEUnified.ZoomBridge.narrow_outside
#print axioms SHEUnified.ZoomBridge.narrow_outside
#check @SHEUnified.ZoomBridge.no_mass_moment
#print axioms SHEUnified.ZoomBridge.no_mass_moment
#check @SHEUnified.ZoomBridge.ordered_exterior
#print axioms SHEUnified.ZoomBridge.ordered_exterior
#check @SHEUnified.ZoomBridge.outerWidth_gt
#print axioms SHEUnified.ZoomBridge.outerWidth_gt
#check @SHEUnified.ZoomBridge.outerWidth_pull
#print axioms SHEUnified.ZoomBridge.outerWidth_pull
#check @SHEUnified.ZoomBridge.pull_mean
#print axioms SHEUnified.ZoomBridge.pull_mean
#check @SHEUnified.ZoomBridge.pulled_difference
#print axioms SHEUnified.ZoomBridge.pulled_difference
#check @SHEUnified.ZoomBridge.gate_all
#print axioms SHEUnified.ZoomBridge.gate_all
#check @SHEUnified.ZoomBridge.smoothing_all
#print axioms SHEUnified.ZoomBridge.smoothing_all
#check @SHEUnified.ZoomBridge.smoothing_of_physical
#print axioms SHEUnified.ZoomBridge.smoothing_of_physical
