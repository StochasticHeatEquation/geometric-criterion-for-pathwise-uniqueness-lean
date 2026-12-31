import Unified.DotTakeover.PowersFull24
import Unified.Theory07.ActualY
import Mathlib

noncomputable section
namespace L29Moment
open Real MeasureTheory Set Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
set_option maxHeartbeats 2400000

def cap (c R t : ℝ) := (Icc (c-R) (c+R)).indicator (fun x => (1-(x-c)^2/R^2)^2) t

theorem cap_int (c R : ℝ) (h : 0 < R) :
    Integrable (cap c R) ∧ (∫ t, cap c R t) = 16*R/15 := by
  let f := fun x : ℝ => (1-(x-c)^2/R^2)^2
  let F := fun x : ℝ => (x-c)-2*(x-c)^3/(3*R^2)+(x-c)^5/(5*R^4)
  have hf : Continuous f := by unfold f; fun_prop
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have hx := (hasDerivAt_id' x).sub_const c
    unfold F f
    convert (hx.sub (((hx.pow 3).const_mul 2).div_const (3*R^2))).add
      ((hx.pow 5).div_const (5*R^4)) using 1
    <;> first | rfl | (field_simp; ring)
  have he : c-R ≤ c+R := by linarith
  change Integrable ((Icc (c-R) (c+R)).indicator f) ∧
    (∫ t, (Icc (c-R) (c+R)).indicator f t) = _
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn_Icc,?_⟩
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he
      (show ContinuousOn F _ from (show Continuous F by unfold F; fun_prop).continuousOn)
      (fun x _ => hd x) (hf.intervalIntegrable _ _)]
  unfold F
  field_simp
  ring

theorem sharp_variance {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) : 0 < diag n ∧ 9/(125*(diag n)^2) ≤ width n := by
  have hi : Integrable (fun t => n t^2) := by simpa only [sq] using hn.square
  have hd : 0 < diag n := by
    refine lt_of_le_of_ne (integral_nonneg fun t => sq_nonneg (n t)) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (n t)) hi).mp he.symm
    have hz' : n =ᵐ[volume] 0 := by
      filter_upwards [hz] with t ht
      exact sq_eq_zero_iff.mp ht
    have hmass := hn.mass
    rw [integral_congr_ae hz'] at hmass
    simp at hmass
  refine ⟨hd,?_⟩
  let c := avg n id
  let R := 3/(5*diag n)
  let a := 2/(5*diag n)
  have hr : 0 < R := by unfold R; positivity
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hc,hw⟩ := PowersFull.centered hn hm
  change (∫ t,n t*(c-t)^2) = width n at hw
  obtain ⟨hb,hval⟩ := cap_int c R hr
  have hi' := integral_mono_ae (hn.integrable.sub (hc.div_const (R^2)))
    ((hi.const_mul a).add (hb.div_const (4*a))) (by
      filter_upwards [hn.nonneg] with t ht
      change n t - n t*(c-t)^2/R^2 ≤ a*n t^2 + cap c R t/(4*a)
      rw [show n t - n t*(c-t)^2/R^2 = n t*(1-(t-c)^2/R^2) by ring]
      by_cases he : t ∈ Icc (c-R) (c+R)
      · rw [cap,indicator_of_mem he,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (2*a*n t-(1-(t-c)^2/R^2))]
      · rw [cap,indicator_of_notMem he,zero_div,add_zero]
        refine (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr
          ((one_le_div (by positivity : 0 < R^2)).mpr ?_))).trans (by positivity)
        simp only [mem_Icc,not_and_or,not_le] at he
        rcases he with he|he
        · nlinarith
        · nlinarith)
  simp only [Pi.sub_apply,Pi.add_apply] at hi'
  unfold c at hw
  rw [integral_sub hn.integrable (hc.div_const (R^2)),
    integral_add (hi.const_mul a) (hb.div_const (4*a)),integral_div,integral_div,
    integral_const_mul,hn.mass,hw,hval] at hi'
  change 1 - width n/R^2 ≤ a*diag n + 16*R/15/(4*a) at hi'
  have he : a*diag n + 16*R/15/(4*a) = 4/5 := by unfold a R; field_simp; ring
  rw [he] at hi'
  have hw' := (le_div_iff₀ (by positivity : 0 < R^2)).mp
    (show 1/5 ≤ width n/R^2 by linarith)
  exact le_trans (by unfold R; field_simp; norm_num) hw'

#print axioms sharp_variance
end L29Moment
