import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Convolution
noncomputable section
namespace Unified.Theory07

/-- Probability densities on the line, with a finite quadratic integral. -/
structure Density (h : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ h x
  integrable : Integrable h
  mass : (∫ x, h x) = 1
  square : Integrable (fun x => h x * h x)

/-- A bounded density vanishing off a compact interval. -/
structure Test (k : ℝ → ℝ) : Prop extends Density k where
  bounded : ∃ C : ℝ, ∀ x, |k x| ≤ C
  localized : ∃ R : ℝ, ∀ x ∉ Icc (-R) R, k x = 0

def uniform (E : Set ℝ) : ℝ → ℝ := E.indicator (fun _ => (volume.real E)⁻¹)

theorem uniform_test {E : Set ℝ} {R : ℝ} (he : MeasurableSet E)
    (hsub : E ⊆ Icc (-R) R) (hne : volume E ≠ 0) : Test (uniform E) := by
  have hfin : volume E < ∞ := (measure_mono hsub).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))
  have hp : 0 < volume.real E := ENNReal.toReal_pos hne hfin.ne
  constructor
  · constructor
    · exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ E <;> simp [uniform, hx, hp.le]
    · exact (integrable_indicator_iff he).2 (integrableOn_const hfin.ne)
    · rw [uniform, integral_indicator_const _ he, smul_eq_mul, mul_inv_cancel₀ hp.ne']
    · have eq : (fun x => uniform E x * uniform E x) =
          E.indicator (fun _ => (volume.real E)⁻¹ * (volume.real E)⁻¹) := by
        funext x
        by_cases hx : x ∈ E <;> simp [uniform, hx]
      rw [eq]
      exact (integrable_indicator_iff he).2 (integrableOn_const hfin.ne)
  · refine ⟨(volume.real E)⁻¹, fun x => ?_⟩
    by_cases hx : x ∈ E <;> simp [uniform, hx, hp.le, abs_of_pos (inv_pos.mpr hp)]
  · exact ⟨R, fun x hx => indicator_of_notMem (mt (@hsub x) hx) _⟩

/-- Testing all bounded pieces includes every bounded measurable superlevel set.
Localizing the comparison avoids any global integrability condition on F. -/
theorem density_test_upper_bound {F : ℝ → ℝ} {a : ℝ} (hf : LocallyIntegrable F volume)
    (test : ∀ k, Test k → (∫ x, F x * k x) ≤ a) : ∀ᵐ x ∂(volume : Measure ℝ), F x ≤ a := by
  have localBound (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (-(n : ℝ)) n → F x ≤ a := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    have hc : IsCompact (Icc (-(n : ℝ)) n) := isCompact_Icc
    refine ae_le_of_forall_setIntegral_le (f := F) (g := fun _ => a)
      (μ := volume.restrict (Icc (-(n : ℝ)) n)) (hf.integrableOn_isCompact hc)
      (integrableOn_const hc.measure_ne_top) ?_
    intro s hs hfin
    rw [Measure.restrict_apply hs] at hfin
    rw [Measure.restrict_restrict hs]
    let E := s ∩ Icc (-(n : ℝ)) n
    change (∫ x in E, F x) ≤ ∫ _ in E, a
    by_cases hz : volume E = 0
    · rw [setIntegral_measure_zero _ hz, setIntegral_measure_zero _ hz]
    have he : MeasurableSet E := hs.inter measurableSet_Icc
    have hp : 0 < volume.real E := ENNReal.toReal_pos hz hfin.ne
    have h := test _ (uniform_test he inter_subset_right hz)
    have eq : (fun x => F x * uniform E x) =
        E.indicator (fun x => F x * (volume.real E)⁻¹) := by
      funext x
      by_cases hx : x ∈ E <;> simp [uniform, hx]
    rw [eq, integral_indicator he, integral_mul_const, ← div_eq_mul_inv] at h
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (div_le_iff₀ hp).mp h
  filter_upwards [ae_all_iff.mpr localBound] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n (abs_le.mp hn.le)

/-- The nonnegative weighted gap vanishes a.e. -/
theorem slackness {F h : ℝ → ℝ} {a : ℝ} (hh : Density h)
    (hub : ∀ᵐ x ∂(volume : Measure ℝ), F x ≤ a) (hi : Integrable (fun x => F x * h x))
    (he : (∫ x, F x * h x) = a) :
    ∀ᵐ x ∂(volume : Measure ℝ), (0 < h x → F x = a) ∧ (h x = 0 → F x ≤ a) := by
  have hn : 0 ≤ᵐ[volume] (fun x => a * h x - F x * h x) := by
    filter_upwards [hub, hh.nonneg] with x hx hhx
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx hhx)
  have ha := hh.integrable.const_mul a
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ha.sub hi)).mp (by
    rw [integral_sub ha hi, integral_const_mul, hh.mass, he, mul_one, sub_self])
  filter_upwards [hub, hz] with x hx heq
  change a * h x - F x * h x = 0 at heq
  exact ⟨fun hp => mul_right_cancel₀ hp.ne' (sub_eq_zero.mp heq).symm, fun _ => hx⟩

theorem positive_part {f h : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) (hh : Density h)
    (hub : ∀ᵐ x ∂(volume : Measure ℝ), f x - s * h x ≤ a)
    (hi : Integrable (fun x => (f x - s * h x) * h x))
    (he : (∫ x, (f x - s * h x) * h x) = a) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = max (f x - a) 0 / s := by
  filter_upwards [slackness hh hub hi he, hh.nonneg] with x hx hn
  rcases hn.eq_or_lt with hz | hp
  · have hb := hx.2 hz.symm
    rw [← hz, mul_zero, sub_zero] at hb
    rw [← hz, max_eq_right (sub_nonpos.mpr hb), zero_div]
  · have eq := hx.1 hp
    rw [eq_div_iff hs.ne', max_eq_left (by nlinarith : 0 ≤ f x - a)]
    linarith

#print axioms uniform_test
#print axioms density_test_upper_bound
#print axioms slackness
#print axioms positive_part
end Unified.Theory07

namespace Unified.Theory07

variable {h k : ℝ → ℝ} {ℓ s : ℝ}

def kernel (ℓ x y : ℝ) := Real.exp (-ℓ * |x - y|)

def potential (ℓ : ℝ) (h : ℝ → ℝ) (x : ℝ) := ∫ y, kernel ℓ x y * h y

def expKernel (ℓ u : ℝ) := Real.exp (-ℓ * |u|)

theorem potential_eq_convolution (ℓ : ℝ) (h : ℝ → ℝ) :
    potential ℓ h = expKernel ℓ ⋆ h := by
  funext x
  simp only [convolution_lsmul_swap, smul_eq_mul, potential, expKernel, kernel]

def energy (ℓ s : ℝ) (h : ℝ → ℝ) :=
  (∫ x, h x * potential ℓ h x) - s * ∫ x, h x * h x

def fieldValue (ℓ s : ℝ) (h : ℝ → ℝ) (x : ℝ) := potential ℓ h x - s * h x

def pair (ℓ s : ℝ) (h k : ℝ → ℝ) := ∫ x, fieldValue ℓ s h x * k x

theorem kernel_norm (hl : 0 < ℓ) (x y : ℝ) : ‖kernel ℓ x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, kernel, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (abs_nonneg _)

theorem kernel_cont (ℓ : ℝ) : Continuous (fun z : ℝ × ℝ => kernel ℓ z.1 z.2) :=
  (continuous_const.mul (continuous_fst.sub continuous_snd).abs).rexp

theorem potential_meas (ℓ : ℝ) (hh : Density h) :
    AEStronglyMeasurable (potential ℓ h) volume := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => kernel ℓ z.1 z.2 * h z.2)
      (volume.prod volume) :=
    (kernel_cont ℓ).aestronglyMeasurable.mul hh.integrable.aestronglyMeasurable.comp_snd
  exact hm.integral_prod_right'

theorem potential_bounds (hl : 0 < ℓ) (hh : Density h) (x : ℝ) :
    0 ≤ potential ℓ h x ∧ potential ℓ h x ≤ 1 := by
  have hc : Continuous (kernel ℓ x) :=
    (continuous_const.mul (continuous_const.sub continuous_id).abs).rexp
  have hi := hh.integrable.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (kernel_norm hl x))
  constructor
  · unfold potential
    apply integral_nonneg_of_ae
    filter_upwards [hh.nonneg] with y hy using mul_nonneg (Real.exp_pos _).le hy
  · refine (integral_mono_ae hi hh.integrable ?_).trans hh.mass.le
    filter_upwards [hh.nonneg] with y hy
    exact mul_le_of_le_one_left hy ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using kernel_norm hl x y))

theorem potential_norm (hl : 0 < ℓ) (hh : Density h) (x : ℝ) :
    ‖potential ℓ h x‖ ≤ 1 := by
  obtain ⟨ha,hb⟩ := potential_bounds hl hh x
  rwa [Real.norm_eq_abs, abs_of_nonneg ha]

theorem field_local (hl : 0 < ℓ) (s : ℝ) (hh : Density h) :
    LocallyIntegrable (fieldValue ℓ s h) volume := by
  have hp : LocallyIntegrable (potential ℓ h) volume :=
    (locallyIntegrable_const (1 : ℝ)).mono (potential_meas ℓ hh)
      (Eventually.of_forall fun x => by simpa only [norm_one] using potential_norm hl hh x)
  exact hp.sub (hh.integrable.const_mul s).locallyIntegrable

theorem Density.cross (hh : Density h) (hk : Density k) :
    Integrable (fun x => h x * k x) := by
  refine (hh.square.add hk.square).mono'
    (hh.integrable.aestronglyMeasurable.mul hk.integrable.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro x
  change ‖h x * k x‖ ≤ h x * h x + k x * k x
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (h x + k x), sq_nonneg (h x - k x)]

theorem potential_symmetric (hl : 0 < ℓ) (hh : Density h) (hk : Density k) :
    (∫ x, potential ℓ h x * k x) = ∫ y, potential ℓ k y * h y := by
  let G := fun x y => kernel ℓ x y * (k x * h y)
  have hi : Integrable (Function.uncurry G) (volume.prod volume) :=
    (hk.integrable.mul_prod hh.integrable).bdd_mul (kernel_cont ℓ).aestronglyMeasurable
      (Eventually.of_forall fun z => kernel_norm hl z.1 z.2)
  calc
    _ = ∫ x, ∫ y, G x y := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change (∫ y, kernel ℓ x y * h y) * k x = ∫ y, G x y
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change kernel ℓ x y * h y * k x = kernel ℓ x y * (k x * h y)
      rw [mul_assoc, mul_comm (h y) (k x)]
    _ = ∫ y, ∫ x, G x y := integral_integral_swap (f := G) hi
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∫ x, G x y) = (∫ x, kernel ℓ y x * k x) * h y
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change Real.exp (-ℓ * |x - y|) * (k x * h y) = Real.exp (-ℓ * |y - x|) * k x * h y
      rw [abs_sub_comm x y, mul_assoc]

theorem field_integrable (hl : 0 < ℓ) (s : ℝ) (hh : Density h) (hk : Density k) :
    Integrable (fun x => fieldValue ℓ s h x * k x) := by
  have hi := hk.integrable.bdd_mul (potential_meas ℓ hh)
    (Eventually.of_forall (potential_norm hl hh))
  simpa only [fieldValue, sub_mul, mul_assoc, Pi.sub_def] using
    hi.sub ((hh.cross hk).const_mul s)

theorem pair_eval (hl : 0 < ℓ) (s : ℝ) (hh : Density h) (hk : Density k) :
    pair ℓ s h k = (∫ x, potential ℓ h x * k x) - s * ∫ x, h x * k x := by
  have hi := hk.integrable.bdd_mul (potential_meas ℓ hh)
    (Eventually.of_forall (potential_norm hl hh))
  simp only [pair, fieldValue, sub_mul, mul_assoc]
  rw [integral_sub hi ((hh.cross hk).const_mul s), integral_const_mul]

theorem pair_symm (hl : 0 < ℓ) (s : ℝ) (hh : Density h) (hk : Density k) :
    pair ℓ s h k = pair ℓ s k h := by
  rw [pair_eval hl s hh hk, pair_eval hl s hk hh, potential_symmetric hl hh hk]
  have eq : (∫ x, h x * k x) = ∫ x, k x * h x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm (h x) (k x))
  rw [eq]

theorem pair_self (hl : 0 < ℓ) (s : ℝ) (hh : Density h) :
    pair ℓ s h h = energy ℓ s h := by
  rw [pair_eval hl s hh hh, energy]
  have eq : (∫ x, potential ℓ h x * h x) = ∫ x, h x * potential ℓ h x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [eq]

def mix (t : ℝ) (h k : ℝ → ℝ) (x : ℝ) := (1 - t) * h x + t * k x

theorem Density.mix_valid (hh : Density h) (hk : Density k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Density (mix t h k) := by
  have ha := hh.integrable.const_mul (1-t)
  have hb := hk.integrable.const_mul t
  constructor
  · filter_upwards [hh.nonneg, hk.nonneg] with x hx hy
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  · exact ha.add hb
  · unfold mix
    rw [integral_add ha hb, integral_const_mul, integral_const_mul, hh.mass, hk.mass]
    ring
  · have eq : (fun x => mix t h k x * mix t h k x) =
        fun x => ((1-t)^2 * (h x * h x) + (2*(1-t)*t) * (h x * k x)) +
          t^2 * (k x * k x) := by
      funext x
      unfold mix
      ring
    rw [eq]
    exact ((hh.square.const_mul _).add ((hh.cross hk).const_mul _)).add (hk.square.const_mul _)

theorem pair_mix {g : ℝ → ℝ} (hl : 0 < ℓ) (s t : ℝ)
    (hg : Density g) (hh : Density h) (hk : Density k) :
    pair ℓ s g (mix t h k) = (1-t) * pair ℓ s g h + t * pair ℓ s g k := by
  have eq : (fun x => fieldValue ℓ s g x * mix t h k x) =
      fun x => (1-t) * (fieldValue ℓ s g x * h x) + t * (fieldValue ℓ s g x * k x) := by
    funext x
    unfold mix
    ring
  unfold pair
  rw [eq, integral_add ((field_integrable hl s hg hh).const_mul _)
    ((field_integrable hl s hg hk).const_mul _), integral_const_mul, integral_const_mul]

theorem energy_mix (hl : 0 < ℓ) (s : ℝ) (hh : Density h) (hk : Density k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    energy ℓ s (mix t h k) = energy ℓ s h + t *
      (2 * (pair ℓ s h k - energy ℓ s h) +
        t * (energy ℓ s h - 2 * pair ℓ s h k + energy ℓ s k)) := by
  have hm := hh.mix_valid hk ht
  rw [← pair_self hl s hm, pair_mix hl s t hm hh hk,
    pair_symm hl s hm hh, pair_symm hl s hm hk,
    pair_mix hl s t hh hh hk, pair_mix hl s t hk hh hk,
    pair_self hl s hh, pair_self hl s hk, pair_symm hl s hk hh]
  ring

/-- Exact one-sided first variation, without differentiating under an integral. -/
theorem variation (hl : 0 < ℓ) (hh : Density h)
    (hmax : ∀ g, Density g → energy ℓ s g ≤ energy ℓ s h) (hk : Density k) :
    pair ℓ s h k ≤ energy ℓ s h := by
  let A := 2 * (pair ℓ s h k - energy ℓ s h)
  let B := energy ℓ s h - 2 * pair ℓ s h k + energy ℓ s k
  by_contra hnot
  have hgt := lt_of_not_ge hnot
  have ha : 0 < A := mul_pos (by norm_num) (sub_pos.mpr hgt)
  have hb : 0 < |B| + 1 := by linarith [abs_nonneg B]
  obtain ⟨t, ht, hsmall⟩ := exists_between (lt_min zero_lt_one (div_pos ha hb))
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, (lt_min_iff.mp hsmall).1.le⟩
  have hlt := (lt_div_iff₀ hb).mp (lt_min_iff.mp hsmall).2
  have pos : 0 < A + t * B := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs B) ht.le]
  have hle := hmax _ (hh.mix_valid hk ht')
  rw [energy_mix hl s hh hk ht'] at hle
  exact (lt_add_of_pos_right _ (mul_pos ht pos)).not_ge hle

theorem energy_maximizer_equation (hl : 0 < ℓ) (hs : 0 < s) (hh : Density h)
    (hmax : ∀ g, Density g → energy ℓ s g ≤ energy ℓ s h) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = max (potential ℓ h x - energy ℓ s h) 0 / s := by
  have ub := density_test_upper_bound (a := energy ℓ s h) (field_local hl s hh)
    (fun _ hk => variation hl hh hmax hk.toDensity)
  exact positive_part (f := potential ℓ h) hs hh ub (field_integrable hl s hh hh) (pair_self hl s hh)


/-- The original quantifiers, with the maximizer value named explicitly. -/
theorem maximizer_equation {m₀ : ℝ} (hl : 0 < ℓ) (hs : 0 < s)
    (hn : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ h x) (hm : (∫ x, h x) = 1) (h₂ : MemLp h 2 volume)
    (he : energy ℓ s h = m₀)
    (hmax : ∀ g : ℝ → ℝ, (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ g x) → (∫ x, g x) = 1 →
      MemLp g 2 volume → energy ℓ s g ≤ m₀) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = max (potential ℓ h x - m₀) 0 / s := by
  have hi : Integrable h := by
    by_contra hh
    rw [integral_undef hh] at hm
    exact zero_ne_one hm
  have hd : Density h := ⟨hn, hi, hm, by
    simpa only [pow_two] using (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp h₂⟩
  rw [← he]
  apply energy_maximizer_equation hl hs hd
  intro g hg
  rw [he]
  apply hmax g hg.nonneg hg.mass
  apply (memLp_two_iff_integrable_sq hg.integrable.aestronglyMeasurable).mpr
  simpa only [pow_two] using hg.square

/-- The same identity in standard convolution notation. -/
theorem convolution_equation (hl : 0 < ℓ) (hs : 0 < s) (hh : Density h)
    (hmax : ∀ g, Density g → energy ℓ s g ≤ energy ℓ s h) :
    ∀ᵐ x ∂(volume : Measure ℝ), h x = max ((expKernel ℓ ⋆ h) x - energy ℓ s h) 0 / s := by
  rw [← potential_eq_convolution]
  exact energy_maximizer_equation hl hs hh hmax

#print axioms convolution_equation
#print axioms maximizer_equation
#check maximizer_equation

#print axioms potential_symmetric
#print axioms variation
#print axioms energy_maximizer_equation
end Unified.Theory07
