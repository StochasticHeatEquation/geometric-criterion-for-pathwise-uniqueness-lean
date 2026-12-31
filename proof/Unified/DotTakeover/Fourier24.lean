import Unified.DotTakeover.FourierTheory24
import Unified.Theory07.Powers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory FourierTransform Real Set Filter
open scoped Convolution
open Unified.Theory07
namespace SHEUnified.Group24.Fourier
set_option maxHeartbeats 220000

variable {n : ℝ → ℝ} {l a b x z : ℝ}

def embedReal (f : ℝ → ℝ) : ℝ → ℂ := fun x => (f x : ℂ)
def spectrum (n : ℝ → ℝ) (k : ℝ) : ℝ := ‖𝓕 (embedReal n) (k / (2*π))‖^2

def U (l : ℝ) (n : ℝ → ℝ) := avg n (fun t =>
  avg n (fun u => l*|t-u| * kernel l t u))

def mean (l a b : ℝ) (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, n t * mixKernel l a b (x-t)

/-- Explicit angular-frequency convention for the real test function n. -/
theorem angular_ft (n : ℝ → ℝ) (k : ℝ) :
    𝓕 (embedReal n) (k/(2*π)) =
      ∫ t : ℝ, (n t : ℂ) * Complex.exp ((-(k*t):ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show -2*π*t*(k/(2*π)) = -(k*t) by field_simp, smul_eq_mul]
  exact mul_comm _ _

theorem spectrum_real (hn : Density n) (k : ℝ) :
    spectrum n k =
    (avg n (fun t => cos (k*t)))^2 + (avg n (fun t => sin (k*t)))^2 := by
  let F := fun t : ℝ => (n t : ℂ) * Complex.exp ((-(k*t):ℝ) * Complex.I)
  have hi : Integrable F := by
    have hi' : Integrable (embedReal n) := hn.integrable.ofReal
    have hc : Continuous (fun t : ℝ => Complex.exp ((-(k*t):ℝ) * Complex.I)) := by fun_prop
    exact hi'.mul_bdd hc.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun t => by simp [Complex.norm_exp])
  have hr : (∫ t, F t).re = avg n (fun t => cos (k*t)) := by
    change RCLike.re (∫ t, F t) = _
    rw [← integral_re hi,avg]
    apply integral_congr_ae
    filter_upwards with t
    change (F t).re = _
    simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero,Real.cos_neg]
  have hj : (∫ t, F t).im = -avg n (fun t => sin (k*t)) := by
    change RCLike.im (∫ t, F t) = _
    rw [← integral_im hi,avg,← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    change (F t).im = _
    simp only [F,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im,zero_mul,add_zero,Real.sin_neg,mul_neg]
  rw [spectrum,angular_ft]
  change ‖∫ t, F t‖^2 = _
  have h := Complex.sq_norm_sub_sq_re (∫ t, F t)
  rw [hr,hj,neg_sq] at h
  linarith only [h]

theorem den_two (hn : Density n) : MemLp n 2 volume :=
  (memLp_two_iff_integrable_sq hn.integrable.aestronglyMeasurable).mpr
    (by simpa only [pow_two] using hn.square)

theorem spectrum_bounds (hn : Density n) (k : ℝ) :
    0 ≤ spectrum n k ∧ spectrum n k ≤ 1 := by
  have h := norm_fourier_le_integral_norm (embedReal n) (k/(2*π))
  have e : (∫ x, ‖embedReal n x‖) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) hn.mass
    filter_upwards [hn.nonneg] with x hx
    simp [embedReal,abs_of_nonneg hx]
  rw [e] at h
  exact ⟨sq_nonneg _,by simpa only [one_pow,spectrum] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩

theorem parseval (hn : Density n) :
    Integrable (spectrum n) ∧ (∫ k, spectrum n k) = 2*π*diag n := by
  have hi : Integrable (embedReal n) := hn.integrable.ofReal
  have h₂ : MemLp (embedReal n) 2 volume := (den_two hn).ofReal
  have h := real_pair hi hi h₂ h₂ (r := fun ξ => ‖𝓕 (embedReal n) ξ‖^2)
    (p := fun t => (n t)^2)
    (fun t => by rw [RCLike.inner_apply]; simp only [embedReal,Complex.conj_ofReal,Complex.ofReal_mul,pow_two])
    (fun ξ => by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl)
  have e := angular (p := fun ξ => ‖𝓕 (embedReal n) ξ‖^2)
    (v := ∫ t, (n t)^2) h.1 h.2
  unfold spectrum diag
  exact e

theorem mix_bound (hl : 0 < l) (a b t : ℝ) :
    ‖mixKernel l a b t‖ ≤ |a| + |b| := by
  let y := l*|t|
  have hy : 0 ≤ y := by unfold y; positivity
  have he : exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hye : y*exp (-y) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos y)]
    linarith [Real.add_one_le_exp y]
  rw [mixKernel,Real.norm_eq_abs,neg_mul,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
  change |a*y+b| * exp (-y) ≤ _
  refine (mul_le_mul_of_nonneg_right (abs_add_le (a*y) b) (Real.exp_pos _).le).trans ?_
  rw [abs_mul,abs_of_nonneg hy,add_mul,mul_assoc]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hye)
    (mul_le_of_le_one_right (abs_nonneg _) he)

theorem mean_slice (hn : Density n) (hl : 0 < l) (a b x : ℝ) :
    Integrable (fun t => n t * mixKernel l a b (x-t)) := by
  have hc : Continuous (fun t => mixKernel l a b (x-t)) := by unfold mixKernel; fun_prop
  exact hn.integrable.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun t =>
    mix_bound hl a b (x-t))

theorem mean_int (hn : Density n) (hl : 0 < l) (a b : ℝ) :
    Integrable (mean l a b n) := by
  have hk : Integrable (mixKernel l a b) := (mix_int hl a b).re
  change Integrable (n ⋆[ContinuousLinearMap.mul ℝ ℝ] mixKernel l a b)
  exact hn.integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk

theorem mean_two (hn : Density n) (hl : 0 < l) (a b : ℝ) :
    MemLp (mean l a b n) 2 volume := by
  have hi := mean_int hn hl a b
  have H (x : ℝ) : ‖mean l a b n x‖ ≤ |a| + |b| := by
    unfold mean
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono_ae (mean_slice hn hl a b x).norm
      (hn.integrable.mul_const (|a|+|b|)) (by
        filter_upwards [hn.nonneg] with t ht
        rw [norm_mul,Real.norm_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (mix_bound hl a b (x-t)) ht)
    simpa only [integral_mul_const,hn.mass,one_mul] using h
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  simpa only [pow_two] using hi.mul_bdd hi.aestronglyMeasurable (Eventually.of_forall H)

theorem mean_ft (hn : Density n) (hl : 0 < l) (a b ξ : ℝ) :
    𝓕 (embedReal (mean l a b n)) ξ =
      𝓕 (embedReal n) ξ * (W l a b (2*π*ξ) : ℂ) := by
  have e : embedReal (mean l a b n) =
      embedReal n ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t => (mixKernel l a b t : ℂ)) := by
    funext x
    rw [convolution_def]
    change Complex.ofReal (∫ t, n t * mixKernel l a b (x-t)) =
      ∫ t, (n t : ℂ) * (mixKernel l a b (x-t) : ℂ)
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  have hi : Integrable (embedReal n) := hn.integrable.ofReal
  rw [e, fourier_mul_convolution_eq hi (mix_int hl a b), mix_ft hl]

theorem mean_pair (hn : Density n) (hl : 0 < l) (a b : ℝ) :
    (∫ x, n x * mean l a b n x) = a*U l n + b*interaction l n n := by
  have hx (x : ℝ) :
      mean l a b n x = a * mean l 1 0 n x + b * mean l 0 1 n x := by
    unfold mean
    rw [← integral_const_mul,← integral_const_mul,
        ← integral_add ((mean_slice hn hl 1 0 x).const_mul a)
          ((mean_slice hn hl 0 1 x).const_mul b)]
    apply integral_congr_ae
    filter_upwards with t
    unfold mixKernel
    ring
  have hu : mean l 1 0 n = (fun x => avg n (fun t => l*|x-t| * kernel l x t)) := by
    ext x
    simp [mean,mixKernel,avg,kernel]
  have hc : mean l 0 1 n = potential l n := by
    ext x
    simp [mean,mixKernel,potential,kernel,mul_comm]
  have hi (c d : ℝ) : Integrable (fun x => n x * mean l c d n x) :=
    (den_two hn).integrable_mul (mean_two hn hl c d)
  have e : (fun x => n x * mean l a b n x) =
      (fun x => a*(n x * mean l 1 0 n x) + b*(n x * mean l 0 1 n x)) := by
    funext x
    rw [hx]
    ring
  rw [e,integral_add ((hi 1 0).const_mul a) ((hi 0 1).const_mul b),
    integral_const_mul,integral_const_mul,hu,hc]
  rfl

theorem kernel_parseval (hn : Density n) (hl : 0 < l) (a b : ℝ) :
    Integrable (fun k => W l a b k * spectrum n k) ∧
      (∫ k, W l a b k * spectrum n k) = 2*π*(a*U l n+b*interaction l n n) := by
  have hi : Integrable (embedReal n) := hn.integrable.ofReal
  have h₂ : MemLp (embedReal n) 2 volume := (den_two hn).ofReal
  have gi : Integrable (embedReal (mean l a b n)) := (mean_int hn hl a b).ofReal
  have g₂ : MemLp (embedReal (mean l a b n)) 2 volume := (mean_two hn hl a b).ofReal
  have h := real_pair hi gi h₂ g₂
    (r := fun ξ => W l a b (2*π*ξ) * ‖𝓕 (embedReal n) ξ‖^2)
    (p := fun t => n t * mean l a b n t)
    (fun t => by rw [RCLike.inner_apply]; simp only [embedReal,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm])
    (fun ξ => by
      rw [mean_ft hn hl,RCLike.inner_apply,Complex.ofReal_mul,Complex.ofReal_pow]
      rw [mul_comm (𝓕 (embedReal n) ξ),mul_assoc, RCLike.mul_conj]
      rfl)
  have r := angular (p := fun ξ => W l a b (2*π*ξ) * ‖𝓕 (embedReal n) ξ‖^2)
    (v := a*U l n + b*interaction l n n) h.1 (h.2.trans (mean_pair hn hl a b))
  simpa only [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity), spectrum] using r

set_option maxHeartbeats 900000

def prim (l a b k : ℝ) :=
  2*(b*arctan (k/l)+a*((k/l)/(1+(k/l)^2)))

theorem derivative (hl : 0 < l) (a b k : ℝ) : HasDerivAt (prim l a b) (W l a b k) k := by
  have ht : HasDerivAt (fun t : ℝ => t/l) (1/l) k := (hasDerivAt_id' k).div_const l
  have h1 := (hasDerivAt_const k (1:ℝ)).add (ht.pow 2)
  have hd := ((ht.arctan.const_mul b).add
    ((ht.div h1 (by dsimp; positivity)).const_mul a)).const_mul 2
  convert hd using 1
  · funext y
    simp only [prim, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  unfold W
  dsimp
  field_simp
  ring

theorem level (hl : 0 < l) (ha : 0 ≤ a) (hz : 0 < z) (hs : 0 ≤ W l a b z)
    (k : ℝ) : (|k| ≤ z → W l a b z ≤ W l a b k) ∧
      (z ≤ |k| → W l a b k ≤ W l a b z) := by
  let Z := (z/l)^2
  let K := (k/l)^2
  have hZ : 0 ≤ Z := sq_nonneg _
  have hK : 0 ≤ K := sq_nonneg _
  have h : 0 ≤ a+b+(b-a)*Z := by
    have hh := (le_div_iff₀ (by positivity : 0 < l*(1+Z)^2)).mp hs
    linarith only [hh]
  have hq : 0 ≤ (a+b+(b-a)*Z)*(1+K) + 2*a*(1+Z) := by positivity
  have E : W l a b k - W l a b z =
      2 * (Z-K) * ((a+b+(b-a)*Z)*(1+K) + 2*a*(1+Z)) /
        (l*(1+K)^2*(1+Z)^2) := by
    unfold W K Z
    field_simp
    ring
  have he : (|k|/l)^2 = K := by rw [div_pow,sq_abs]; unfold K; rw [div_pow]
  constructor
  · intro hk
    have hm : K ≤ Z := by
      rw [← he]
      exact pow_le_pow_left₀ (by positivity : 0 ≤ |k|/l) (div_le_div_of_nonneg_right hk hl.le) 2
    rw [← sub_nonneg,E]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) hq)
      (by positivity)
  · intro hk
    have hm : Z ≤ K := by
      rw [← he]
      exact pow_le_pow_left₀ (div_nonneg hz.le hl.le) (div_le_div_of_nonneg_right hk hl.le) 2
    rw [← sub_nonpos,E]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hm)) hq) (by positivity)

theorem compare_integral (hn : Density n) (hl : 0 < l)
    (ha : 0 ≤ a) (hz : 0 < z) (hs : 0 ≤ W l a b z) :
    2*π*(a*U l n+b*interaction l n n) - W l a b z * (2*π*diag n) ≤
      ∫ k in Ioc (-z) z, W l a b k - W l a b z := by
  let s := W l a b z
  let H := fun k => W l a b k - s
  have hh : Continuous H := by
    unfold H W
    fun_prop (disch := intros; positivity)
  have hi : Integrable (Set.indicator (Ioc (-z) z) H) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h : (∫ k, W l a b k*spectrum n k - s*spectrum n k) ≤
      ∫ k, Set.indicator (Ioc (-z) z) H k := by
    refine integral_mono ((kernel_parseval hn hl a b).1.sub ((parseval hn).1.const_mul s)) hi ?_
    intro k
    obtain ⟨h₀,h₁⟩ := spectrum_bounds hn k
    obtain ⟨hin,hout⟩ := level hl ha hz hs k
    change W l a b k*spectrum n k - s*spectrum n k ≤ Set.indicator (Ioc (-z) z) H k
    rw [← sub_mul]
    by_cases hk : k ∈ Ioc (-z) z
    · rw [indicator_of_mem hk]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hin (abs_le.mpr ⟨hk.1.le,hk.2⟩))) h₁
    rw [indicator_of_notMem hk]
    have hk' : z ≤ |k| := le_of_not_gt fun he =>
      hk ⟨(abs_lt.mp he).1,(abs_lt.mp he).2.le⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hout hk')) h₀
  rw [integral_sub (kernel_parseval hn hl a b).1 ((parseval hn).1.const_mul s),(kernel_parseval hn hl a b).2,
    integral_const_mul,(parseval hn).2,integral_indicator measurableSet_Ioc] at h
  exact h

theorem bathtub (hn : Density n) (hl : 0 < l)
    (ha : 0 ≤ a) (hz : 0 < z) (hs : 0 ≤ W l a b z) :
    a*U l n+b*interaction l n n ≤ W l a b z * diag n +
      (prim l a b z-W l a b z*z)/π := by
  let s := W l a b z
  let H := fun k => W l a b k - s
  have hh : Continuous H := by
    unfold H W
    fun_prop (disch := intros; positivity)
  have h := compare_integral hn hl ha hz hs
  change 2*π*(a*U l n+b*interaction l n n) - s*(2*π*diag n) ≤ ∫ k in Ioc (-z) z, H k at h
  rw [← intervalIntegral.integral_of_le (by linarith : -z ≤ z)] at h
  have dh (k : ℝ) : HasDerivAt (fun u => prim l a b u - s*u) (H k) k := by
    simpa only [H,mul_one] using!
      (derivative hl a b k).sub ((hasDerivAt_id' k).const_mul s)
  have ho : prim l a b (-z) = -prim l a b z := by
    rw [prim,prim,neg_div,arctan_neg,neg_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ => dh k)
    (hh.intervalIntegrable _ _),ho] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ Real.pi_pos]
  unfold s at h
  linarith only [h]

def slope (l b x : ℝ) := 2*(1+b+(b-1)*x^2)/(l*(1+x^2)^2)

theorem fourier (hn : Density n) (hl : 0 < l)
    (_hb : -1 ≤ b) (hx : 0 < x) (hs : 0 ≤ slope l b x) :
    U l n + b * interaction l n n ≤ slope l b x * diag n +
      (2*(b*arctan x+x/(1+x^2)) - slope l b x*l*x)/π := by
  have he : W l 1 b (l*x) = slope l b x := by
    rw [W,mul_div_cancel_left₀ _ hl.ne']; rfl
  have h := bathtub hn hl (by norm_num : (0:ℝ) ≤ 1) (mul_pos hl hx) (b := b)
    (hs.trans he.ge)
  rw [he,prim,mul_div_cancel_left₀ _ hl.ne',one_mul,one_mul,← mul_assoc (slope l b x)] at h
  exact h

theorem universal (hn : Density n) (hl : 0 < l) :
    U l n ≤ 1/π := by
  have he : slope l 0 1 = 0 := by norm_num [slope]
  have h := fourier hn hl (by norm_num : (-1:ℝ) ≤ 0)
    (by norm_num : (0:ℝ) < 1) he.ge
  rw [he] at h
  norm_num at h ⊢
  exact h

theorem c_bound (hn : Density n) (hl : 0 < l) (hz : 0 < z) :
    let h := 2*l/(l^2+z^2)
    interaction l n n ≤ h * diag n + (2*arctan (z/l)-h*z)/π := by
  intro h
  have he : W l 0 1 z = h := by
    unfold W h
    field_simp
    ring
  have hh : 0 ≤ W l 0 1 z := by rw [he]; unfold h; positivity
  have e := bathtub hn hl (le_refl (0:ℝ)) hz hh
  simpa only [he,zero_mul,zero_add,one_mul,prim,add_zero] using e


/-- All three inequalities, with independent quantifiers for the two cutoffs. -/
theorem cert_fourier (hn : Density n) (hl : 0 < l) :
    (∀ b : ℝ, -1 ≤ b → ∀ x : ℝ, 0 < x →
      let s := 2*(1+b+(b-1)*x^2)/(l*(1+x^2)^2)
      0 ≤ s → U l n + b*interaction l n n ≤
        s*diag n + (2*(b*arctan x + x/(1+x^2))-s*l*x)/π) ∧
    U l n ≤ 1/π ∧
    (∀ z : ℝ, 0 < z →
      let h := 2*l/(l^2+z^2)
      interaction l n n ≤ h*diag n + (2*arctan (z/l)-h*z)/π) := by
  exact ⟨fun _ hb _ hx hs => fourier hn hl hb hx hs, universal hn hl,
    fun _ hz => c_bound hn hl hz⟩

/-- Ordinary, unbundled assumptions and ordinary Lebesgue integrals. -/
theorem cert_fourier_integral (hn : ∀ᵐ t ∂volume, 0 ≤ n t)
    (hm : (∫ t, n t) = 1) (h₂ : MemLp n 2 volume) (hl : 0 < l) :
    let K := fun t u : ℝ => exp (-l * |t-u|)
    let D := ∫ t, (n t)^2
    let C := ∫ t, n t * ∫ u, K t u * n u
    let U₀ := ∫ t, n t * ∫ u, n u * (l*|t-u| * K t u)
    (∀ b : ℝ, -1 ≤ b → ∀ x : ℝ, 0 < x →
      let s := 2*(1+b+(b-1)*x^2)/(l*(1+x^2)^2)
      0 ≤ s → U₀ + b*C ≤ s*D + (2*(b*arctan x+x/(1+x^2))-s*l*x)/π) ∧
    U₀ ≤ 1/π ∧
    (∀ z : ℝ, 0 < z →
      let h := 2*l/(l^2+z^2)
      C ≤ h*D + (2*arctan (z/l)-h*z)/π) := by
  have hi : Integrable n := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have sq : Integrable (fun t => n t * n t) := h₂.integrable_mul h₂
  exact cert_fourier (n := n) ⟨hn,hi,hm,sq⟩ hl

/-- Specialization to the fixed exponent and the original finite-second-moment
    density class. That last moment is not needed for the Fourier estimates. -/
theorem cert_fourier_fixed (hn : Density n)
    (_h₂ : Integrable (fun t => n t * t^2)) :
    let l : ℝ := 119/100
    let D := diag n
    let C := interaction l n n
    let U₀ := avg n (fun t => avg n (fun u => l*|t-u| * kernel l t u))
    (∀ b : ℝ, -1 ≤ b → ∀ x : ℝ, 0 < x →
      let s := 2*(1+b+(b-1)*x^2)/(l*(1+x^2)^2)
      0 ≤ s → U₀ + b*C ≤ s*D + (2*(b*arctan x+x/(1+x^2))-s*l*x)/π) ∧
    U₀ ≤ 1/π ∧
    (∀ z : ℝ, 0 < z →
      let h := 2*l/(l^2+z^2)
      C ≤ h*D + (2*arctan (z/l)-h*z)/π) :=
  cert_fourier hn (show (0:ℝ) < 119/100 by norm_num)

/-- The fixed pair-distance integral, definitionally the expression used
    for the 14th zero-based coordinate in Unified.Theory07.Grid.actualY. -/
theorem actual (hn : Density n) :
    avg n (fun t => avg n (fun u =>
      (119/100)*|t-u| * kernel (119/100) t u)) ≤ 1/π :=
  universal hn (show (0:ℝ) < 119/100 by norm_num)

end SHEUnified.Group24.Fourier
end
