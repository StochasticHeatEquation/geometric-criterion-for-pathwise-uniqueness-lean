import Unified.Local16.WhiteStripMomentBase

/-! The random noise clock of the projected and clipped Walsh input. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified.Conv
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.WhiteStripMoment
open Unified.Local17.Short
open Theory05.Walsh.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {T r : ℝ≥0} {D b γ q M K N : ℝ}
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {A : ℝ →ᵇ ℝ}

open G17Closed.Actual (clip)

def input (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (b γ : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  Weighted.weight hd hT (Damped.input b T γ u s ω y)

def clipped (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (b γ : ℝ) (u : Paths.Field Ω) (n : ℕ) :=
  clip (fun ω => (stop D b u T n ω : WithTop ℝ≥0)) (input hd hT b γ u)

theorem clip_pred [F.IsRightContinuous] (hd : 4 ≤ D) (hT : (T:ℝ) < 1)
    (hb : 0 ≤ b) (γ : ℝ) (hu : Paths.PredictableField F.predictable u) (n : ℕ) :
    Tail.Pred F (clipped hd hT b γ u n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := (Damped.pred hT.le hb hu γ).comp (Weighted.weight hd hT).continuous.measurable
  exact Measurable.ite (measurable_fst (β:=ℝ)
    (predictable_stochasticInterval (stop_time D b hu T n))) hm measurable_const

omit m in
theorem clip_clock (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (b γ : ℝ)
    (u : Paths.Field Ω) (n : ℕ) (ω : Ω) :
    Tail.clock 2 0 T (clipped hd hT b γ u n) ω =
      Tail.clock 2 0 (stop D b u T n ω) (input hd hT b γ u) ω := by
  have hc := NNReal.coe_le_coe.mpr (stop_le D b u T n ω)
  unfold Tail.clock
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  simp only [indicator,mem_Ioc,clipped,clip,Real.toNNReal_pos,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe,NNReal.coe_zero]
  split_ifs <;> first | rfl | (solve | simp) | grind

omit m in
theorem input_bound (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b) (hg : γ < 1)
    {s : ℝ≥0} (hs : s ≤ T) (u : Paths.Field Ω) (ω : Ω) (y : ℝ) :
    ‖input hd hT b γ u s ω y‖ ≤ Weighted.C * heatKernel (D/2-s) y *
      (Real.exp (-b * (s:ℝ)) * (u s ω y : ℝ))^γ := by
  have he := (Real.exp_pos (-b * (s:ℝ))).le
  have hu := NNReal.coe_nonneg (u s ω y)
  have ha := Weighted.weight_atom_sq hd hT hs y
  rw [← Weighted.C_sq,← mul_pow] at ha
  have hc := mul_nonneg Weighted.C_nonneg (heatKernel_nonneg (D/2-s) y)
  rw [input,Damped.input,Conv.integrand,map_smul,map_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg he,Real.norm_of_nonneg (Real.rpow_nonneg hu _),← mul_assoc,mul_comm,
    Real.mul_rpow he hu]
  exact mul_le_mul (le_of_sq_le_sq ha hc) (mul_le_mul_of_nonneg_right
    (Real.self_le_rpow_of_le_one he (decay_le hb s) hg.le) (Real.rpow_nonneg hu _))
    (mul_nonneg he (Real.rpow_nonneg hu _)) hc

omit m in
theorem slice_bound (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b) (hg : 0 < γ) (hg' : γ < 1)
    (u : Paths.Field Ω) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ (T:ℝ)) (y : ℝ) :
    ‖input hd hT b γ u t.toNNReal ω y‖ₑ ^ (2:ℝ) ≤
      ENNReal.ofReal (Weighted.C^(2:ℝ)) *
        (U D b u ω (t,y)^(2*γ) * ENNReal.ofReal (Weighted.w D (t,y))^(2-2*γ)) := by
  let w := heatKernel (D/2-t) y
  let v := Real.exp (-b*t) * (u t.toNNReal ω y : ℝ)
  have hw : 0 ≤ w := heatKernel_nonneg _ _
  have hv : 0 ≤ v := mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)
  have hs := Real.toNNReal_le_iff_le_coe.mpr htT
  have h := input_bound hd hT hb hg' hs u ω y
  rw [Real.coe_toNNReal _ ht] at h
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  change ENNReal.ofReal ((Weighted.C * w * v ^ γ) ^ (2:ℝ)) =
    ENNReal.ofReal (Weighted.C ^ (2:ℝ)) *
      (ENNReal.ofReal (w*v)^(2*γ) * ENNReal.ofReal w^(2-2*γ))
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hv) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hw (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hw hv) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg Weighted.C_nonneg _),mul_comm ((w*v)^(2*γ)),
    Real.mul_rpow (mul_nonneg Weighted.C_nonneg hw) (Real.rpow_nonneg hv _),
    Real.mul_rpow Weighted.C_nonneg hw,← Real.rpow_mul hv,mul_comm γ (2:ℝ),
    Real.mul_rpow hw hv,← mul_assoc (w ^ (2-2*γ)),← Real.rpow_add' hw
      (by linarith : 2-2*γ+2*γ ≠ 0),sub_add_cancel,mul_assoc]

def coeff (D γ : ℝ) := ENNReal.ofReal (Weighted.C^(2:ℝ)) * Weighted.holderC D 2 (2*γ)

theorem coeff_ne (D : ℝ) (hg' : γ < 1) : coeff D γ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Weighted.holderC_finite (by linarith) _ _)

theorem clock_bound (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b) (hg : 0 < γ) (hg' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (n : ℕ) (ω : Ω) :
    Tail.clock 2 0 T (clipped hd hT b γ u n) ω ≤
      coeff D γ * R D b u T n ω ^ (2*γ) := by
  let t := stop D b u T n ω
  have ht := NNReal.coe_le_coe.mpr (stop_le D b u T n ω)
  have ht' : (t:ℝ) < 1 := ht.trans_lt hT
  have hm := meas D b hu ω
  have hh := Weighted.holder_short hd t.val_nonneg ht' (le_refl (2:ℝ))
    (by positivity : 0 < 2*γ) (by linarith) hm
  have hl := ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr ht'.le)
    (by linarith : 0 ≤ 1-2*γ/2)
  have h := hh.trans (mul_le_mul_right (mul_le_of_le_one_right' hl) _)
  rw [clip_clock,coeff,mul_assoc,mul_comm (Weighted.holderC _ _ _)]
  apply le_trans _ (mul_le_mul_right h _)
  have hm' : Measurable (fun p => U D b u ω p^(2*γ) *
      ENNReal.ofReal (Weighted.w D p)^(2-2*γ)) :=
    (hm.pow_const _).mul ((Weighted.measurable_w D).ennreal_ofReal.pow_const _)
  rw [Tail.clock,NNReal.coe_zero,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Weighted.strip,lintegral_prod _ hm'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => slice_bound hd hT hb hg hg' u ω hs.1.le (hs.2.le.trans ht) y

theorem clock_finite (hd : 4 ≤ D) (hT : (T:ℝ) < 1) (hb : 0 ≤ b)
    (hg : 0 < γ) (hg' : γ < 1) (hu : Paths.PredictableField F.predictable u)
    (n : ℕ) (Q : Measure Ω) :
    ∀ᵐ ω ∂Q, Tail.clock 2 0 T (clipped hd hT b γ u n) ω ≠ ∞ :=
  ae_of_all _ fun ω => ne_top_of_le_ne_top (ENNReal.mul_ne_top (coeff_ne D hg')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
        (R_le D b hu T n ω)))) (clock_bound hd hT hb hg hg' hu n ω)

end Unified.Local16.WhiteStripMoment
