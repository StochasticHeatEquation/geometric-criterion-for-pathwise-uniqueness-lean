import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory FourierTransform Real Set Filter
open scoped SchwartzMap ContDiff Convolution ComplexInnerProductSpace ComplexConjugate
namespace SHEUnified.Group24.Fourier
set_option maxHeartbeats 1500000

abbrev LC := Lp ℂ 2 (volume : Measure ℝ)

/- The integral Fourier transform of an L¹ ∩ L² function agrees a.e. with
   its L² transform, by comparison against all smooth compactly supported tests. -/
theorem agree {f : ℝ → ℂ} (hi : Integrable f) (hf : MemLp f 2 volume) :
    (⇑(𝓕 (hf.toLp f) : LC)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf.toLp f) : LC)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hk
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let u := h₁.toSchwartzMap h₂
  have e := congrArg (fun d : 𝓢'(ℝ, ℂ) => d u)
    (Lp.fourier_toTemperedDistribution_eq (hf.toLp f))
  change 𝓕 (Lp.toTemperedDistribution (hf.toLp f)) u =
    Lp.toTemperedDistribution (𝓕 (hf.toLp f) : LC) u at e
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at e
  have swap : (∫ x, 𝓕 u x • f x) = ∫ y, u y • 𝓕 f y := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner u.integrable hi
  have eq : (∫ x, 𝓕 u x • hf.toLp f x) = ∫ x, 𝓕 u x • f x := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [eq,swap] at e
  have hu (x : ℝ) : u x = (g x : ℂ) := rfl
  simpa only [hu, Complex.coe_smul] using e.symm

theorem real_pair {f g : ℝ → ℂ} (fi : Integrable f) (gi : Integrable g)
    (f2 : MemLp f 2 volume) (g2 : MemLp g 2 volume) {r p : ℝ → ℝ}
    (hx : ∀ x, inner ℂ (f x) (g x) = (p x : ℂ))
    (hk : ∀ ξ, inner ℂ (𝓕 f ξ) (𝓕 g ξ) = (r ξ : ℂ)) :
    Integrable r ∧ (∫ ξ, r ξ) = ∫ x, p x := by
  let F := f2.toLp f
  let G := g2.toLp g
  have h₁ : (fun x => inner ℂ (F x) (G x)) =ᵐ[volume] (fun x => (p x : ℂ)) := by
    filter_upwards [f2.coeFn_toLp,g2.coeFn_toLp] with x h h'
    change inner ℂ (f2.toLp f x) (g2.toLp g x) = _
    rw [h,h',hx]
  have h₂ : (fun ξ => inner ℂ ((𝓕 F : LC) ξ) ((𝓕 G : LC) ξ)) =ᵐ[volume]
      (fun ξ => (r ξ : ℂ)) := by
    filter_upwards [agree fi f2,agree gi g2] with x h h'
    unfold F G
    rw [h,h',hk]
  constructor
  · have hi := (L2.integrable_inner (𝕜 := ℂ) (𝓕 F : LC) (𝓕 G : LC)).congr h₂
    exact hi.re
  · have e := Lp.inner_fourier_eq F G
    rw [L2.inner_def,L2.inner_def,integral_congr_ae h₂, integral_congr_ae h₁,
      integral_complex_ofReal,integral_complex_ofReal] at e
    exact Complex.ofReal_injective e

theorem angular {p : ℝ → ℝ} {v : ℝ} (hp : Integrable p) (he : (∫ k, p k) = v) :
    Integrable (fun k => p (k/(2*π))) ∧ (∫ k, p (k/(2*π))) = 2*π*v := by
  have h : 0 < 2*π := by positivity
  refine ⟨hp.comp_div h.ne',?_⟩
  rw [Measure.integral_comp_div p, he, abs_of_pos h, smul_eq_mul]

/- The convolution of two one-sided exponentials is the one-sided
   first moment. Reflection recovers the even kernels up to the null point 0. -/
variable {l a b : ℝ}

def side (l : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun t => (Real.exp (-l*t) : ℂ)

def sqSide (l : ℝ) : ℝ → ℂ := side l ⋆[ContinuousLinearMap.mul ℂ ℂ] side l

theorem side_int (hl : 0 < l) : Integrable (side l) := by
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (Integrable.ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl) 0))

theorem sqSide_int (hl : 0 < l) : Integrable (sqSide l) :=
  (side_int hl).integrable_convolution _ (side_int hl)

theorem sqSide_eq (l x : ℝ) : sqSide l x = x * side l x := by
  have E : (fun t => side l t * side l (x-t)) =
      (Ioo 0 x).indicator (fun _ => (Real.exp (-l*x) : ℂ)) := by
    funext t
    by_cases ht : 0 < t
    · by_cases hx : t < x
      · simp only [side,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),
          indicator_of_mem (show x-t ∈ Ioi (0:ℝ) from sub_pos.mpr hx),
          indicator_of_mem (show t ∈ Ioo 0 x from ⟨ht,hx⟩),← Complex.ofReal_mul,← Real.exp_add]
        ring_nf
      · simp [side,ht,hx,sub_pos]
    · simp [side,ht]
  rw [sqSide,convolution_def]
  change (∫ t, side l t * side l (x-t)) = _
  rw [E,integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,
    sub_zero,Complex.real_smul]
  by_cases hx : 0 < x
  · simp [max_eq_left hx.le, side,hx]
  simp [max_eq_right (not_lt.mp hx),side,hx]

def pole (l k : ℝ) : ℂ := ((l:ℂ) + k * Complex.I)⁻¹

theorem side_ft (hl : 0 < l) (ξ : ℝ) :
    𝓕 (side l) ξ = pole l (2*π*ξ) := by
  let A := -((l:ℂ) + (2*π*ξ : ℝ) * Complex.I)
  have ha : A.re < 0 := by simp [A,hl]
  rw [fourier_real_eq_integral_exp_smul]
  have E : (fun t : ℝ => Complex.exp (↑(-2*π*t*ξ) * Complex.I) • side l t) =
      (Ioi 0).indicator (fun t : ℝ => Complex.exp (A*t)) := by
    funext t
    by_cases ht : t ∈ Ioi (0:ℝ)
    · rw [side,indicator_of_mem ht,indicator_of_mem ht,smul_eq_mul,
        Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      unfold A
      push_cast
      ring
    simp [side,ht]
  rw [E,integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi ha]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  unfold A pole
  rw [neg_div_neg_eq,one_div]

theorem sqSide_ft (hl : 0 < l) (ξ : ℝ) :
    𝓕 (sqSide l) ξ = (pole l (2*π*ξ))^2 := by
  rw [sqSide,fourier_mul_convolution_eq (side_int hl) (side_int hl),side_ft hl,pow_two]

theorem ft_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun t => f t + g t) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq,smul_add]
  exact integral_add ((fourierIntegral_convergent_iff ξ).mpr hf)
    ((fourierIntegral_convergent_iff ξ).mpr hg)

theorem ft_const_mul (f : ℝ → ℂ) (a : ℂ) (ξ : ℝ) :
    𝓕 (fun t => a * f t) ξ = a * 𝓕 f ξ := by
  rw [fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [smul_eq_mul]; ring)

def W (l a b k : ℝ) :=
  2*(a+b+(b-a)*(k/l)^2)/(l*(1+(k/l)^2)^2)

def mixKernel (l a b t : ℝ) : ℝ := (a*l*|t| + b) * exp (-l*|t|)

def halfMix (l a b : ℝ) (t : ℝ) : ℂ := (a*l:ℝ) * sqSide l t + (b:ℂ) * side l t

theorem halfMix_int (hl : 0 < l) (a b : ℝ) : Integrable (halfMix l a b) :=
  ((sqSide_int hl).const_mul _).add ((side_int hl).const_mul _)

theorem mix_ae (l a b : ℝ) :
    (fun t => (mixKernel l a b t : ℂ)) =ᵐ[volume]
      fun t => halfMix l a b t + halfMix l a b (-t) := by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
  rcases ht.lt_or_gt with ht|ht
  · simp [halfMix,sqSide_eq,side,ht,not_lt.mpr ht.le,mixKernel,abs_of_neg ht]
    ring
  · simp [halfMix,sqSide_eq,side,ht,not_lt.mpr ht.le,mixKernel,abs_of_pos ht]
    ring

theorem mix_int (hl : 0 < l) (a b : ℝ) : Integrable (fun t => (mixKernel l a b t : ℂ)) :=
  ((halfMix_int hl a b).add (halfMix_int hl a b).comp_neg).congr (mix_ae l a b).symm

theorem halfMix_ft (hl : 0 < l) (a b ξ : ℝ) :
    𝓕 (halfMix l a b) ξ =
    (a*l:ℝ) * (pole l (2*π*ξ))^2 + (b:ℂ) * pole l (2*π*ξ) := by
  unfold halfMix
  rw [ft_add ((sqSide_int hl).const_mul _) ((side_int hl).const_mul _),
    ft_const_mul,ft_const_mul,side_ft hl,sqSide_ft hl]

theorem poles (hl : 0 < l) (a b k : ℝ) :
    (a*l:ℝ) * (pole l k)^2 + (b:ℂ) * pole l k +
    ((a*l:ℝ) * (pole l (-k))^2 + (b:ℂ) * pole l (-k)) = (W l a b k : ℂ) := by
  let u := (l:ℂ) + k * Complex.I
  let v := (l:ℂ) + (-k:ℝ) * Complex.I
  have hd : (l:ℂ)^2 + (k:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : l^2 + k^2 ≠ 0)
  have eq : u*v = (l:ℂ)^2 + (k:ℂ)^2 := by
    unfold u v
    push_cast
    calc
      _ = (l:ℂ)^2 - (k:ℂ)^2 * Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hn : u*v ≠ 0 := eq ▸ hd
  have hu : u ≠ 0 := left_ne_zero_of_mul hn
  have hv : v ≠ 0 := right_ne_zero_of_mul hn
  have h₁ : pole l k + pole l (-k) = 2*(l:ℂ)/((l:ℂ)^2 + (k:ℂ)^2) := by
    change u⁻¹ + v⁻¹ = _
    rw [← eq]
    field_simp
    unfold u v
    push_cast
    ring
  have h₂ : pole l k * pole l (-k) = ((l:ℂ)^2 + (k:ℂ)^2)⁻¹ := by
    change u⁻¹ * v⁻¹ = _
    rw [← eq,mul_inv]
  have er : W l a b k =
      a*l*((2*l/(l^2+k^2))^2-2*(l^2+k^2)⁻¹) + b*(2*l/(l^2+k^2)) := by
    unfold W
    field_simp
    ring
  rw [er]
  push_cast
  rw [← h₁,← h₂]
  ring

theorem mix_ft (hl : 0 < l) (a b ξ : ℝ) :
    𝓕 (fun t => (mixKernel l a b t : ℂ)) ξ = (W l a b (2*π*ξ) : ℂ) := by
  have h := halfMix_int hl a b
  rw [Real.fourier_congr_ae (mix_ae l a b),ft_add h h.comp_neg,
    ← fourierInv_eq_fourier_comp_neg, fourierInv_eq_fourier_neg,halfMix_ft hl,halfMix_ft hl,
    mul_neg]
  exact poles hl a b _

end SHEUnified.Group24.Fourier
end
