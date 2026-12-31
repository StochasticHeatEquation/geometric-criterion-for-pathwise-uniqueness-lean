import Unified.Theory12.HeatAbsorbedProfileCore
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

def z (γ : ℝ) (f g : ℝ → ℝ) (r x : ℝ) :=
  (max (g x ^ (1-γ) - (1-γ)*(r*f x)) 0) ^ (1-γ)⁻¹
def src (γ : ℝ) (f g : ℝ → ℝ) (r x : ℝ) := f x * z γ f g r x ^ γ

theorem plus_pow {p x : ℝ} (hp : 1 < p) :
    HasDerivAt (fun t : ℝ => max t 0 ^ p) (p * max x 0 ^ (p-1)) x := by
  rcases lt_trichotomy 0 x with h|rfl|h
  · rw [max_eq_left h.le]
    exact (Real.hasDerivAt_rpow_const (x:=x) (p:=p) (.inr hp.le)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ ht => by simp only [max_eq_left (le_of_lt ht)])
  · have a : 0 < p := zero_lt_one.trans hp
    have b := Real.hasDerivAt_rpow_const (x:=0) (p:=p) (.inr hp.le)
    rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at b
    rw [max_self,Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero]
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine (b.tendsto_slope.if' (p:=fun x : ℝ => 0 ≤ x) (tendsto_const_nhds (x:=(0:ℝ)))).congr' ?_
    filter_upwards with t
    by_cases e : 0 ≤ t
    · simp [slope_def_field,e]
    simp [slope_def_field,e,max_eq_right (le_of_not_ge e),Real.zero_rpow a.ne']
  rw [max_eq_right h.le,Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero]
  exact (hasDerivAt_const x ((0:ℝ)^p)).congr_of_eventuallyEq
    ((gt_mem_nhds h).mono fun _ ht => by simp only [max_eq_right (le_of_lt ht)])

variable {f : ℝ → ℝ}

theorem z_deriv (hp : 0 < γ) (hq : γ < 1) (f g : ℝ → ℝ) (x v : ℝ) :
    HasDerivAt (fun r => z γ f g r x) (-src γ f g v x) v := by
  have p := sub_pos.mpr hq
  have a := (((hasDerivAt_id' v).mul_const (f x)).const_mul (1-γ)).const_sub (g x ^ (1-γ))
  have b := (plus_pow (one_lt_inv₀ p |>.mpr (sub_lt_self _ hp))).comp v a
  unfold src z
  rw [← Real.rpow_mul (le_max_right _ _),
    show (1-γ)⁻¹ * γ = (1-γ)⁻¹-1 by field_simp; ring]
  convert b using 1
  all_goals first | rfl | field_simp

theorem z_int (hp : 0 < γ) (hq : γ < 1) (f g : ℝ → ℝ) (x : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (fun v => src γ f g v x) (Ioc 0 r) := by
  have c : Continuous (fun v => src γ f g v x) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun v =>
      (z_deriv hp hq f g x v).continuousAt).rpow_const fun _ => .inr hp.le)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp (c.intervalIntegrable 0 r)

theorem z_eq (hp : 0 < γ) (hq : γ < 1) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ g x) (hr : 0 ≤ r) :
    z γ f g r x = g x - ∫ v in Ioc 0 r, src γ f g v x := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (z_int hp hq f g x hr)
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => z_deriv hp hq f g x v) i.neg
  have e : z γ f g 0 x = g x := by
    rw [z,zero_mul,mul_zero,sub_zero,max_eq_left (Real.rpow_nonneg hx _),
      Real.rpow_rpow_inv hx (sub_pos.mpr hq).ne']
  rw [intervalIntegral.integral_of_le hr,integral_neg,e] at a
  linarith

theorem src_nonneg (hf : ∀ x, 0 ≤ f x) (γ : ℝ) (g : ℝ → ℝ) (v x : ℝ) :
    0 ≤ src γ f g v x := mul_nonneg (hf _) (Real.rpow_nonneg
      (Real.rpow_nonneg (le_max_right _ _) _) _)

theorem src_bound (hp : 0 < γ) (hq : γ < 1) (hf : ∀ x, 0 ≤ f x)
    {x : ℝ} (hx : 0 ≤ g x) (hr : 0 ≤ r) :
    |src γ f g r x| ≤ f x + f x * g x := by
  have a : 0 ≤ z γ f g r x := Real.rpow_nonneg (le_max_right _ _) _
  have b : z γ f g r x ≤ g x := by
    rw [z_eq hp hq f hx hr]
    exact sub_le_self _ (integral_nonneg fun v => src_nonneg hf _ _ v x)
  rw [abs_of_nonneg (src_nonneg hf _ _ _ _),src,show f x + f x * g x = f x * (1+g x) by ring]
  apply mul_le_mul_of_nonneg_left _ (hf _)
  rcases le_total (z γ f g r x) 1 with l|l
  · exact (Real.rpow_le_one a l hp.le).trans (le_add_of_nonneg_right hx)
  exact (Real.rpow_le_self_of_one_le l hq.le).trans
    (b.trans (le_add_of_nonneg_left zero_le_one))

end HAP
end Unified.Theory12
