import ShortSquare
import Unified.Local18.Descent

/- Truncated-start spectral weight: physical heat comparison and random weight estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.TruncatedSpectral
abbrev FM := FiniteMeasure ℝ

def shortLag (H R : ℝ) := H/(256*R^2)

theorem short_pos {H R : ℝ} (hH : 0 < H) (hR : 1 ≤ R) : 0 < shortLag H R := by
  unfold shortLag; positivity

theorem short_le {H R : ℝ} (hH : 0 < H) (hR : 1 ≤ R) : shortLag H R < H := by
  unfold shortLag
  apply (div_lt_iff₀ (by positivity : 0 < 256*R^2)).mpr
  have h : 1 ≤ R^2 := one_le_pow₀ hR
  nlinarith [mul_le_mul_of_nonneg_left h hH.le]

theorem kernel_ratio {H R z : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hz : |z| ≤ R * Real.sqrt H) :
    heatKernel (H+127*shortLag H R) z ≤ Real.exp 1 * heatKernel H z := by
  let h := shortLag H R
  let S := H+127*h
  have hh : 0 < h := short_pos hH hR
  have hS : 0 < S := by unfold S; positivity
  have hHS : H ≤ S := by unfold S; linarith
  have hsq : z^2 ≤ R^2*H := by
    have q := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hH.le] at q
    exact q
  have hmul : R^2*h = H/256 := by
    unfold h shortLag; field_simp [show R ≠ 0 by linarith] <;> ring
  have hprod : z^2*(S-H) ≤ 2*H*S := by
    have he : S-H = 127*h := by unfold S; ring
    rw [he]
    calc
      _ ≤ (R^2*H)*(127*h) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 127/256*H^2 := by rw [show R^2*H*(127*h)=127*H*(R^2*h) by ring,hmul]; ring
      _ ≤ 2*H*S := by nlinarith [mul_le_mul_of_nonneg_left hHS hH.le]
  have hexp : -z^2/(2*S) ≤ -z^2/(2*H) + 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).mpr
    field_simp [hH.ne',hS.ne']
    nlinarith only [hprod]
  have hpeak : (Real.sqrt (2*Real.pi*S))⁻¹ ≤ (Real.sqrt (2*Real.pi*H))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHS (by positivity)))
  change heatKernel S z ≤ Real.exp 1 * heatKernel H z
  rw [heatKernel,if_pos hS,heatKernel,if_pos hH]
  refine (mul_le_mul hpeak (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [Real.exp_add]; ring

theorem wide_mean_ratio (μ : FM) {H R x : ℝ} (hH : 0 < H) (hR : 1 ≤ R)
    (hsupp : ∀ᵐ y ∂μ.toMeasure, y ∈ Icc (x-R*Real.sqrt H) (x+R*Real.sqrt H)) :
    HeatStart.evolve μ (H+127*shortLag H R) x ≤ Real.exp 1 * HeatStart.evolve μ H x := by
  have hh := short_pos hH hR
  unfold HeatStart.evolve
  rw [← integral_const_mul]
  refine integral_mono_ae (HeatStart.slice_integrable μ (by positivity) x)
    ((HeatStart.slice_integrable μ hH x).const_mul _) ?_
  filter_upwards [hsupp] with y hy
  exact kernel_ratio hH hR (abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩)

theorem exp_poly {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ≥ 0, Real.exp (-c*z^p) ≤ B*(1+z)^(-32:ℝ) := by
  let b := c*(1/2:ℝ)^p
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨L,hL⟩ := Unified.Local18.exp_power_cut hb hp 32
  let M := max L 2
  let B := M^32
  have hM : 2 ≤ M := le_max_right _ _
  have hB : 1 ≤ B := one_le_pow₀ (by linarith)
  refine ⟨B,hB,fun z hz => ?_⟩
  have hq : 0 < 1+z := by positivity
  by_cases hqM : M ≤ 1+z
  · have hz1 : (1+z)/2 ≤ z := by linarith
    have hc' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hz1 hp.le) hc.le
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by norm_num : 0 ≤ (2:ℝ)⁻¹)] at hc'
    have e : -c*z^p ≤ -b*(1+z)^p := by
      unfold b; rw [show (1/2:ℝ) = 2⁻¹ by norm_num]; nlinarith only [hc']
    have t := hL (1+z) ((le_max_left L 2).trans hqM) hq
    have t' : Real.exp (-b*(1+z)^p) ≤ (1+z)^(-32:ℝ) := by
      rw [Real.rpow_neg hq.le,← one_div,le_div_iff₀ (by positivity)]
      rwa [mul_comm]
    exact (Real.exp_le_exp.mpr e).trans (t'.trans (le_mul_of_one_le_left (by positivity) hB))
  · have hsmall : 1+z ≤ M := le_of_not_ge hqM
    have hpow : (1+z)^32 ≤ B := pow_le_pow_left₀ hq.le hsmall _
    have h' : 1 ≤ B*(1+z)^(-32:ℝ) := by
      rw [Real.rpow_neg hq.le,Real.rpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact hpow
    have hnon : -c * z^p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hz p)
    exact (Real.exp_le_one_iff.mpr hnon).trans h'

section probability
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → ℝ} {z C : ℝ}

theorem inverse_bound (hz : 0 ≤ z) (hC : 0 ≤ C) (my : Measurable Y) (mz : Measurable Z)
    (pz : ∀ w, 0 ≤ Z w) (dom : ∀ w, Y w ≤ Z w)
    (tail : P.real {w | Y w ≤ z/2} ≤ C*(1+z)^(-32:ℝ)) :
    Integrable (fun w => (1+Z w)^(-32:ℝ)) P ∧
    (∫ w, (1+Z w)^(-32:ℝ) ∂P) ≤ (C+2^32)*(1+z)^(-32:ℝ) := by
  let B := {w | Y w ≤ z/2}
  let r := ((1+z)/2)^(-32:ℝ)
  have mb : MeasurableSet B := measurableSet_le my measurable_const
  have lo (w) : 0 ≤ (1+Z w)^(-32:ℝ) := Real.rpow_nonneg (by linarith [pz w]) _
  have up (w) : (1+Z w)^(-32:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (pz w)) (by norm_num)
  have i : Integrable (fun w => (1+Z w)^(-32:ℝ)) P := by
    apply (integrable_const (μ:=P) (1:ℝ)).mono' ((mz.const_add _).pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (lo w)]; exact up w
  have j := (integrable_const (μ:=P) (1:ℝ)).indicator mb
  refine ⟨i,(integral_mono i (j.add (integrable_const r)) ?_).trans ?_⟩
  · intro w
    simp only [Pi.add_apply]
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]; exact (up w).trans (le_add_of_nonneg_right (by unfold r; positivity))
    rw [indicator_of_notMem hw,zero_add]
    have lt : z/2 < Y w := lt_of_not_ge hw
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [dom w]) (by norm_num)
  · rw [integral_add' j (integrable_const _),integral_indicator mb,setIntegral_const,smul_eq_mul,mul_one,
      integral_const,probReal_univ,one_smul]
    refine (add_le_add_left tail r).trans_eq ?_
    unfold r
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
    rw [Real.rpow_ofNat]; ring

end probability
end Unified.DotTakeover.TruncatedSpectral
#print axioms Unified.DotTakeover.TruncatedSpectral.kernel_ratio
#print axioms Unified.DotTakeover.TruncatedSpectral.wide_mean_ratio
#print axioms Unified.DotTakeover.TruncatedSpectral.exp_poly
#print axioms Unified.DotTakeover.TruncatedSpectral.inverse_bound
