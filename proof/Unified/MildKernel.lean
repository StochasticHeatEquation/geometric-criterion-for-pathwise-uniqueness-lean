import SheTheorem.HeatKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth backward heat tests at a strictly positive distance from terminal time. -/
open Set Real SheTheorem
open scoped Topology
noncomputable section
namespace Unified.MildKernel

def φ (r y s x : ℝ) := heatKernel (r-s) (y-x)

open scoped ContDiff in
theorem smooth (r y s : ℝ) : ContDiff ℝ ∞ (φ r y s) := by
  unfold φ heatKernel
  by_cases h : 0 < r-s
  · simp only [ite_eq_left h]
    fun_prop (disch := positivity)
  · simp only [ite_eq_right h]
    exact contDiff_const

theorem measurable (r y : ℝ) : Measurable (Function.uncurry (φ r y)) := by
  unfold Function.uncurry φ heatKernel
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
  · fun_prop
  exact measurable_const

variable {r s T : ℝ}

theorem dx (h : s < r) (y x : ℝ) :
    HasDerivAt (φ r y s) ((y-x)/(r-s) * φ r y s x) x := by
  have hr := sub_pos.mpr h
  unfold φ heatKernel
  simp only [ite_eq_left hr]
  have hd := (((((hasDerivAt_id' x).const_sub y).pow 2).neg.div_const (2*(r-s))).exp).const_mul
    (√(2 * π * (r-s)))⁻¹
  convert hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

theorem dxx (h : s < r) (y x : ℝ) :
    HasDerivAt (deriv (φ r y s))
      ((((y-x)/(r-s))^2 - (r-s)⁻¹) * φ r y s x) x := by
  have he : deriv (φ r y s) = fun w => (y-w)/(r-s) * φ r y s w :=
    funext fun w => (dx h y w).deriv
  rw [he]
  convert (((hasDerivAt_id' x).const_sub y).div_const (r-s)).mul (dx h y x) using 1
  ring

theorem time_deriv (h : s < r) (y x : ℝ) :
    HasDerivAt (fun t => φ r y t x) (-(1/2:ℝ) * deriv (deriv (φ r y s)) x) s := by
  have hr := sub_pos.mpr h
  have hp : 0 < 2 * π * (r-s) := by positivity
  have ht := (hasDerivAt_id' s).const_sub r
  have h₁ := ((ht.const_mul (2*π)).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  have h₂ := ((hasDerivAt_const s (-(y-x)^2)).div
    (ht.const_mul 2) (show 2*(r-s) ≠ 0 by positivity)).exp
  have hd := h₁.mul h₂
  rw [(dxx h y x).deriv]
  unfold φ heatKernel
  rw [ite_eq_left hr]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    (√(2*π*(r-t)))⁻¹ * exp (-(y-x)^2 / (2*(r-t)))) ?_ ?_
  · convert hd using 1
    simp only [Pi.inv_apply, Pi.div_apply]
    rw [Real.sq_sqrt hp.le]
    field_simp
    ring
  · filter_upwards [gt_mem_nhds h] with t ht'
    exact ite_eq_left (sub_pos.mpr ht')

theorem continuousOn (h : T < r) (y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => φ r y p.1 p.2) (Icc 0 T ×ˢ univ) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ =>
      (√(2*π*(r-p.1)))⁻¹ * exp (-(y-p.2)^2 / (2*(r-p.1)))) ?_ ?_
  · intro p hp
    have hr := sub_pos.mpr (hp.1.2.trans_lt h)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro p hp
    exact ite_eq_left (sub_pos.mpr (hp.1.2.trans_lt h))

theorem continuousOn_dx (h : T < r) (y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (φ r y p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hw : ContinuousOn (fun p : ℝ × ℝ => (y-p.2)/(r-p.1)) (Icc 0 T ×ˢ univ) :=
    (continuousOn_const.sub continuous_snd.continuousOn).div
      (continuousOn_const.sub continuous_fst.continuousOn)
      (fun _ hp => (sub_pos.mpr (hp.1.2.trans_lt h)).ne')
  exact (hw.mul (continuousOn h y)).congr fun p hp => (dx (hp.1.2.trans_lt h) y p.2).deriv

theorem continuousOn_dxx (h : T < r) (y : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (φ r y p.1)) p.2) (Icc 0 T ×ˢ univ) := by
  have hu : ContinuousOn (fun p : ℝ × ℝ => (r-p.1)⁻¹) (Icc 0 T ×ˢ univ) :=
    (continuousOn_const.sub continuous_fst.continuousOn).inv₀
      (fun _ hp => (sub_pos.mpr (hp.1.2.trans_lt h)).ne')
  have hw := (continuousOn_const (c := y) |>.sub continuous_snd.continuousOn).mul hu
  refine (((hw.pow 2).sub hu).mul (continuousOn h y)).congr fun p hp => ?_
  rw [(dxx (hp.1.2.trans_lt h) y p.2).deriv, div_eq_mul_inv]
  rfl

private theorem quadratic (t u : ℝ) (ht : 0 < t) :
    (u/t)^2 * heatKernel t u ≤ 2 * t⁻¹ * (√(2*π*t))⁻¹ := by
  let z := u^2/(2*t)
  have hz : z * exp (-z) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos z), one_mul]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp z)
  unfold heatKernel
  rw [ite_eq_left ht, neg_div]
  calc
    _ = (2 * t⁻¹ * (√(2*π*t))⁻¹) * (z * exp (-z)) := by
      dsimp only [z]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz

theorem bounds (h : T < r) (y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ x, |φ r y s x| ≤ C ∧
      |deriv (φ r y s) x| ≤ C ∧ |deriv (deriv (φ r y s)) x| ≤ C := by
  have hd := sub_pos.mpr h
  let A := (√(2*π*(r-T)))⁻¹
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ (r-T)⁻¹ * A := by positivity
  refine ⟨A + 3*(r-T)⁻¹*A, by positivity, fun s hs x => ?_⟩
  have ht := hs.2.trans_lt h
  have hp := sub_pos.mpr ht
  have hi := inv_anti₀ hd (sub_le_sub_left hs.2 r)
  have ha : (√(2*π*(r-s)))⁻¹ ≤ A :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 r) (by positivity)))
  have hn : 0 ≤ φ r y s x := heatKernel_nonneg _ _
  have hv : φ r y s x ≤ A := by
    refine (heatKernel_le_at_zero hp (y-x)).trans ?_
    simpa [heatKernel, hp] using ha
  let w := (y-x)/(r-s)
  have hw : w^2 * φ r y s x ≤ 2 * (r-T)⁻¹ * A :=
    (quadratic (r-s) (y-x) hp).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num)) ha (by positivity) (by positivity))
  rw [(dx ht y x).deriv, (dxx ht y x).deriv, abs_mul, abs_mul, abs_of_nonneg hn]
  refine ⟨by linarith, ?_, ?_⟩
  · have hw' : |w| ≤ 1 + w^2 := by nlinarith [sq_nonneg (|w|-1),sq_abs w]
    refine (mul_le_mul_of_nonneg_right hw' hn).trans ?_
    linarith
  · refine (mul_le_mul_of_nonneg_right (abs_sub (w^2) (r-s)⁻¹) hn).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (inv_nonneg.mpr hp.le)]
    have hmul := mul_le_mul hi hv hn (by positivity)
    linarith

end Unified.MildKernel
