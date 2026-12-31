import Unified.Local19.ParameterKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Filter Polynomial Real
open scoped Topology
noncomputable section
namespace Unified.DotTakeover.ShapeTransform
open Unified.Local19

/-- The exact differential operator in the original certificate-shape statement. -/
def D (P : ℝ[X]) : ℝ[X] := X*(1-X)*P.derivative - C 6*X*P
theorem eval_D (P : ℝ[X]) (v : ℝ) :
    (D P).eval v = v*(1-v)*P.derivative.eval v-6*v*P.eval v := by simp [D]

def logistic (A t : ℝ) := exp t / (A+exp t)
def lifted (P : ℝ[X]) (A t : ℝ) := (1-logistic A t)^6*P.eval (logistic A t)

theorem logistic_mem {A : ℝ} (hA : 0 < A) (t : ℝ) : logistic A t ∈ Icc 0 1 := by
  have hp : 0 < A+exp t := add_pos hA (exp_pos _)
  exact ⟨div_nonneg (exp_pos _).le hp.le,(div_le_one hp).mpr (by linarith)⟩

theorem logistic_deriv {A : ℝ} (hA : 0 < A) (t : ℝ) :
    HasDerivAt (logistic A) (logistic A t*(1-logistic A t)) t := by
  have hp : 0 < A+exp t := add_pos hA (exp_pos _)
  convert (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add A) hp.ne' using 1
  · ext r; rfl
  · unfold logistic
    field_simp

theorem lifted_deriv (P : ℝ[X]) {A : ℝ} (hA : 0 < A) (t : ℝ) :
    HasDerivAt (lifted P A) (lifted (D P) A t) t := by
  have hv := logistic_deriv hA t
  have hb := (P.hasDerivAt (logistic A t)).comp t hv
  have hh := ((hasDerivAt_const t (1:ℝ)).sub hv).pow 6
  convert hh.mul hb using 1
  · ext r; rfl
  · simp only [lifted,eval_D,Pi.pow_apply,Pi.sub_apply,Function.comp_apply]
    ring

theorem lifted_bound (P : ℝ[X]) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ A, 0 < A → ∀ t, ‖lifted P A t‖ ≤ M := by
  have hc : Continuous (fun v : ℝ => (1-v)^6*P.eval v) :=
    ((continuous_const.sub continuous_id).pow 6).mul P.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max M 0,le_max_right ..,fun A hA t => (hM _ (logistic_mem hA t)).trans (le_max_left ..)⟩

theorem lifted_cont (P : ℝ[X]) {A : ℝ} (hA : 0 < A) : Continuous (lifted P A) :=
  continuous_iff_continuousAt.mpr (fun t => (lifted_deriv P hA t).continuousAt)

theorem kernel_bound {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    {s : ℝ} (hs : 0 < s) : ‖kernel0 x β s‖ ≤ paramBound s := by
  have h := (safe_x hx hβ (z := (x:ℂ)) (Metric.mem_ball_self (by norm_num))).bound hs
  rw [paramK_real hx hβ hs, Complex.norm_real] at h
  exact h

theorem kernel_cont {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval) :
    ContinuousOn (kernel0 x β) (Ioi 0) := by
  have h := (safe_x hx hβ (z := (x:ℂ)) (Metric.mem_ball_self (by norm_num))).cont
  have he : EqOn (fun s => (paramK x β s).re) (kernel0 x β) (Ioi 0) := by
    intro s hs
    change (paramK x β s).re = _
    rw [paramK_real hx hβ hs,Complex.ofReal_re]
  exact (Complex.continuous_re.comp_continuousOn h).congr he.symm

def shiftedIntegral (x β A : ℝ) (P : ℝ[X]) (t : ℝ) :=
  ∫ s in Ioi (0:ℝ), kernel0 x β s * lifted P A (t+s)

theorem shiftIntegrable {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) (t : ℝ) :
    IntegrableOn (fun s => kernel0 x β s * lifted P A (t+s)) (Ioi 0) := by
  obtain ⟨M,hM,hb⟩ := lifted_bound P
  have hc : Continuous (fun s => lifted P A (t+s)) :=
    (lifted_cont P hA).comp (continuous_const.add continuous_id)
  refine (paramBound_integrable.mul_const M).mono'
    ((kernel_cont hx hβ).mul hc.continuousOn |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul]
  exact mul_le_mul (kernel_bound hx hβ hs) (hb A hA _) (norm_nonneg _) (paramBound_nonneg hs)

theorem shiftedIntegral_deriv {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (shiftedIntegral x β A P) (shiftedIntegral x β A (D P) t) t := by
  obtain ⟨M,hM,hb⟩ := lifted_bound (D P)
  let F := fun u s => kernel0 x β s * lifted P A (u+s)
  let F' := fun u s => kernel0 x β s * lifted (D P) A (u+s)
  have hi : ∀ u : ℝ, Integrable (F u) (volume.restrict (Ioi 0)) := by
    intro u
    exact shiftIntegrable hx hβ hA P u
  have hI := shiftIntegrable hx hβ hA (D P) t
  have hd (u s : ℝ) : HasDerivAt (fun v => F v s) (F' u s) u := by
    have h := (lifted_deriv P hA (u+s)).comp u ((hasDerivAt_id u).add_const s)
    simpa [F,F',Function.comp_def] using h.const_mul (kernel0 x β s)
  have hbound : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ∀ u : ℝ, ‖F' u s‖ ≤ paramBound s*M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro u
    change ‖kernel0 x β s * lifted (D P) A (u+s)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (kernel_bound hx hβ hs) (hb A hA _) (norm_nonneg _) (paramBound_nonneg hs)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) Filter.univ_mem (Eventually.of_forall fun u => (hi u).aestronglyMeasurable)
    (hi t) hI.aestronglyMeasurable (hbound.mono fun _ h u _ => h u)
    (paramBound_integrable.mul_const M) (Eventually.of_forall fun s u _ => hd u s)).2

/-- The transform on logarithmic heat mass. The integrand is exactly the
original shifted polynomial after cancellation of its two denominator powers. -/
def logSharp (x β A : ℝ) (P : ℝ[X]) (t : ℝ) :=
  lifted P A t - shiftedIntegral x β A (D P) t

theorem logSharp_deriv {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (logSharp x β A P) (logSharp x β A (D P) t) t :=
  (lifted_deriv P hA t).sub (shiftedIntegral_deriv hx hβ hA (D P) t)

theorem logSharp_bound {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖logSharp x β A P t‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := lifted_bound P
  obtain ⟨N,hN,hn⟩ := lifted_bound (D P)
  refine ⟨M+14*N,by positivity,fun t => ?_⟩
  calc
    ‖logSharp x β A P t‖ ≤ ‖lifted P A t‖+‖shiftedIntegral x β A (D P) t‖ := norm_sub_le _ _
    _ ≤ M + 14*N := by
      apply add_le_add (hm A hA t)
      refine (norm_integral_le_of_norm_le (paramBound_integrable.mul_const N) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [norm_mul]
        exact mul_le_mul (kernel_bound hx hβ hs) (hn A hA _) (norm_nonneg _) (paramBound_nonneg hs)
      · rw [integral_mul_const,paramBound_mass]


def shiftDenom (v s : ℝ) := 1-v+v*exp s
def shifted (P : ℝ[X]) (v s : ℝ) :=
  (shiftDenom v s)⁻¹^6 * P.eval (v*exp s / shiftDenom v s)
def R (x β : ℝ) (P : ℝ[X]) (v : ℝ) :=
  P.eval v - ∫ s in Ioi (0:ℝ), kernel0 x β s * shifted (D P) v s

theorem shift_denom_eq {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    shiftDenom (logistic A t) s = (A+exp t*exp s)/(A+exp t) := by
  unfold shiftDenom logistic
  have hp : 0 < A+exp t := add_pos hA (exp_pos _)
  field_simp
  ring

theorem shift_denom_pos {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    0 < shiftDenom (logistic A t) s := by
  rw [shift_denom_eq hA]
  positivity

theorem logistic_shift {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    logistic A (t+s) = logistic A t*exp s / shiftDenom (logistic A t) s := by
  rw [shift_denom_eq hA]
  unfold logistic
  rw [exp_add]
  have h₁ : 0 < A+exp t := add_pos hA (exp_pos _)
  have h₂ : 0 < A+exp t*exp s := by positivity
  field_simp

theorem logistic_complement_shift {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    1-logistic A (t+s) = (1-logistic A t)/shiftDenom (logistic A t) s := by
  rw [logistic_shift hA]
  unfold shiftDenom
  have hp : 0 < 1-logistic A t+logistic A t*exp s := shift_denom_pos hA _ _
  field_simp
  ring

theorem lifted_shift (P : ℝ[X]) {A : ℝ} (hA : 0 < A) (t s : ℝ) :
    lifted P A (t+s) = (1-logistic A t)^6*shifted P (logistic A t) s := by
  unfold lifted shifted
  rw [logistic_complement_shift hA,logistic_shift hA,div_pow]
  ring

/-- Literal shift identity, not a redefined certificate kernel. -/
theorem logSharp_eq_R {x β A : ℝ} (hA : 0 < A) (P : ℝ[X]) (t : ℝ) :
    logSharp x β A P t = (1-logistic A t)^6 * R x β P (logistic A t) := by
  unfold logSharp shiftedIntegral R
  simp_rw [lifted_shift _ hA, mul_left_comm (kernel0 x β _)]
  rw [integral_const_mul,mul_sub]
  rfl

theorem kernel_original {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    {s : ℝ} (hs : 0 < s) :
    let d := (2-β)*x
    let p := d+β
    let q := 1-p
    kernel0 x β s = (1-exp (-s/d))^(-q)-1 := by
  dsimp only
  have hd := (rectangle_bounds hx hβ).1
  have he : 0 < 1-exp (-s/((2-β)*x)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd))
  unfold kernel0
  rw [Real.rpow_def_of_pos he]
  ring_nf

def sharp (x β A : ℝ) (P : ℝ[X]) (z : ℝ) : ℝ :=
  if 0 < z then logSharp x β A P ((2-β)*x*log z) else 0

theorem sharp_eq_original {x β A z : ℝ} (hA : 0 < A) (hz : 0 < z) (P : ℝ[X]) :
    let d := (2-β)*x
    let v := z^d/(A+z^d)
    sharp x β A P z = (1-v)^6 * R x β P v := by
  dsimp only
  rw [sharp,ite_eq_left hz,logSharp_eq_R hA]
  have hv : logistic A ((2-β)*x*log z) = z^((2-β)*x)/(A+z^((2-β)*x)) := by
    unfold logistic
    rw [Real.rpow_def_of_pos hz,mul_comm (log z)]
  rw [hv]

theorem sharp_deriv {x β A z : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (hz : 0 < z) (P : ℝ[X]) :
    HasDerivAt (sharp x β A P) (((2-β)*x)/z*sharp x β A (D P) z) z := by
  let d := (2-β)*x
  have hL := (Real.hasDerivAt_log hz.ne').const_mul d
  have h := (logSharp_deriv hx hβ hA P (d*log z)).comp z hL
  have h' : HasDerivAt (fun v => logSharp x β A P (d*log v))
      (d/z*sharp x β A (D P) z) z := by
    convert h using 1
    · rfl
    · simp only [sharp,ite_eq_left hz]
      dsimp [d]
      ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with v hv
  exact ite_eq_left hv

theorem sharp_deriv2 {x β A z : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (hz : 0 < z) (P : ℝ[X]) :
    let d := (2-β)*x
    HasDerivAt (deriv (sharp x β A P))
      ((d^2*sharp x β A (D (D P)) z-d*sharp x β A (D P) z)/z^2) z := by
  dsimp only
  let d := (2-β)*x
  have hD := sharp_deriv hx hβ hA hz (D P)
  have hC := (hasDerivAt_const z d).div (hasDerivAt_id z) hz.ne'
  have h : HasDerivAt (fun v => d/v*sharp x β A (D P) v)
      ((d^2*sharp x β A (D (D P)) z-d*sharp x β A (D P) z)/z^2) z := by
    convert hC.mul hD using 1
    · ext v; rfl
    · simp [d]
      field_simp
      ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with v hv
  exact (sharp_deriv hx hβ hA hv P).deriv

theorem sharp_uniform {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, 0 < z →
      |sharp x β A P z| ≤ M ∧ |z*deriv (sharp x β A P) z| ≤ M ∧
      |z^2*deriv (deriv (sharp x β A P)) z| ≤ M := by
  let d := (2-β)*x
  obtain ⟨M,hM,hm⟩ := logSharp_bound hx hβ hA P
  obtain ⟨N,hN,hn⟩ := logSharp_bound hx hβ hA (D P)
  obtain ⟨J,hJ,hj⟩ := logSharp_bound hx hβ hA (D (D P))
  refine ⟨M+|d| * N+(|d| ^ 2 * J+|d| * N),by positivity,fun z hz => ?_⟩
  have h₀ : |sharp x β A P z| ≤ M := by
    simpa [sharp,hz,d,Real.norm_eq_abs] using hm (d*log z)
  have h₁ : |sharp x β A (D P) z| ≤ N := by
    simpa [sharp,hz,d,Real.norm_eq_abs] using hn (d*log z)
  have h₂ : |sharp x β A (D (D P)) z| ≤ J := by
    simpa [sharp,hz,d,Real.norm_eq_abs] using hj (d*log z)
  have hDN : 0 ≤ |d| * N := mul_nonneg (abs_nonneg _) hN
  have hDJ : 0 ≤ |d| ^ 2 * J := mul_nonneg (sq_nonneg _) hJ
  refine ⟨h₀.trans (by linarith),?_,?_⟩
  · rw [(sharp_deriv hx hβ hA hz P).deriv]
    have he : z*((2-β)*x/z*sharp x β A (D P) z) = d*sharp x β A (D P) z := by
      dsimp [d]; field_simp
    rw [he,abs_mul]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans (by linarith)
  · rw [(sharp_deriv2 hx hβ hA hz P).deriv]
    have he : z^2 * ((((2-β)*x)^2*sharp x β A (D (D P)) z-
      (2-β)*x*sharp x β A (D P) z)/z^2) =
        d^2*sharp x β A (D (D P)) z-d*sharp x β A (D P) z := by
      dsimp [d]; field_simp
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))).trans (by linarith)


/-- Smoothness of the literal transformed factor on positive masses. -/
theorem sharp_contDiffOn {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) : ContDiffOn ℝ 2 (sharp x β A P) (Ioi 0) := by
  have hd : DifferentiableOn ℝ (sharp x β A P) (Ioi 0) := fun z hz =>
    (sharp_deriv hx hβ hA hz P).differentiableAt.differentiableWithinAt
  have hd' : DifferentiableOn ℝ (deriv (sharp x β A P)) (Ioi 0) := fun z hz =>
    (sharp_deriv2 hx hβ hA hz P).differentiableAt.differentiableWithinAt
  have h₂ : ContinuousOn (deriv (deriv (sharp x β A P))) (Ioi 0) := by
    have hc (Q : ℝ[X]) : ContinuousOn (sharp x β A Q) (Ioi 0) :=
      fun z hz => (sharp_deriv hx hβ hA hz Q).continuousAt.continuousWithinAt
    apply ContinuousOn.congr
      (((continuousOn_const.mul (hc (D (D P)))).sub
         (continuousOn_const.mul (hc (D P)))).div (continuousOn_id.pow 2)
        (fun z hz => pow_ne_zero _ hz.ne'))
    intro z hz
    exact (sharp_deriv2 hx hβ hA hz P).deriv
  have h₁ : ContDiffOn ℝ 1 (deriv (sharp x β A P)) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 from by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hd',by simp,contDiffOn_zero.mpr h₂⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 from by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hd,by simp,h₁⟩

theorem sharp_measurable {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) : Measurable (sharp x β A P) := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioi 0) measurableSet_Ioi
  · exact (continuousOn_iff_continuous_domRestrict.mp
      (sharp_contDiffOn hx hβ hA P).continuousOn).measurable
  · have he : ((Ioi (0:ℝ))ᶜ).domRestrict (sharp x β A P) = fun _ => 0 := by
      funext z
      exact ite_eq_right z.property
    rw [he]
    exact measurable_const

theorem sharp_intervalIntegrable {x β A : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval)
    (hA : 0 < A) (P : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (sharp x β A P) volume 0 z := by
  obtain ⟨M,hM,hm⟩ := sharp_uniform hx hβ hA P
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
  apply Integrable.of_bound (sharp_measurable hx hβ hA P).aestronglyMeasurable M
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_eq_abs]
  exact (hm v hv.1).1

/-- The original admissible rectangle lies in the previously verified
kernel majorant rectangle (the rational 1633/4000 is an outward endpoint). -/
theorem admissible_kernel_rectangle {x β : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) :
    x ∈ globalX.interval ∧ β ∈ globalBeta.interval := by
  have hs : 0 < √(6:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (√(6:ℝ))^2 = 6 := Real.sq_sqrt (by norm_num)
  have hroot : 1/√(6:ℝ) ≤ 1633/4000 := by
    apply (div_le_iff₀ hs).2
    nlinarith
  have hx' : x ≤ 1633/4000 := hx.2.trans hroot
  have hx1 : 0 < 1-x := by linarith
  refine ⟨⟨hx.1,hx'⟩,⟨hβ.1,?_⟩⟩
  change β ≤ (1/2:ℝ)
  exact hβ.2.trans ((div_le_iff₀ hx1).2 (by linarith [hx.1]))

def certificateScale (x β : ℝ) : ℝ :=
  let d := (2-β)*x
  let p := d+β
  let c := d/(1-β)
  Gamma p * (1/√(2*π))^p * c^(β/2) / (17/25)

theorem certificateScale_pos {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval) :
    0 < certificateScale x β := by
  have hd : 0 < (2-β)*x := (rectangle_bounds hx hβ).1
  have hb : 0 ≤ β := hβ.1
  have hb' : β ≤ 1/2 := hβ.2
  have hp : 0 < (2-β)*x+β := add_pos_of_pos_of_nonneg hd hb
  have hc : 0 < (2-β)*x/(1-β) := div_pos hd (by linarith)
  have hφ : 0 < 1/√(2*π) := by positivity
  dsimp [certificateScale]
  exact div_pos (mul_pos (mul_pos (Gamma_pos_of_pos hp) (rpow_pos_of_pos hφ _))
    (rpow_pos_of_pos hc _)) (by norm_num)

def Bsharp (x β : ℝ) (P : ℝ[X]) := sharp x β (certificateScale x β) P

/-- Entire bounded-log-derivative and primitive-integrability interface used
by the stopped shape generator, with the literal Gamma and certificate scale
and the complete original shape-parameter rectangle. -/
theorem Bsharp_regular {x β : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (P : ℝ[X]) :
    ContDiffOn ℝ 2 (Bsharp x β P) (Ioi 0) ∧
    Measurable (Bsharp x β P) ∧
    (∀ z, 0 < z → IntervalIntegrable (Bsharp x β P) volume 0 z) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, 0 < z →
      |Bsharp x β P z| ≤ M ∧ |z*deriv (Bsharp x β P) z| ≤ M ∧
      |z^2*deriv (deriv (Bsharp x β P)) z| ≤ M := by
  obtain ⟨hx',hβ'⟩ := admissible_kernel_rectangle hx hβ
  have hA := certificateScale_pos hx' hβ'
  exact ⟨sharp_contDiffOn hx' hβ' hA P,sharp_measurable hx' hβ' hA P,
    fun z hz => sharp_intervalIntegrable hx' hβ' hA P hz,sharp_uniform hx' hβ' hA P⟩

#print axioms admissible_kernel_rectangle
#print axioms sharp_contDiffOn
#print axioms Bsharp_regular

#print axioms kernel_original
#print axioms sharp_eq_original
#print axioms sharp_deriv
#print axioms sharp_deriv2
#print axioms sharp_uniform

#print axioms logSharp_deriv
#print axioms logSharp_bound
end Unified.DotTakeover.ShapeTransform
