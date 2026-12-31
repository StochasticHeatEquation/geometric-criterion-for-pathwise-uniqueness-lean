import Unified.Local17.Drop32
import Unified.Local17.PhysicalBridge
import Unified.Local17.ShortMoment
import Unified.Local17.PhysicalSpectral

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical

/-! Candidate v8, zoom-short-ratios-proof, lines 1–16.
The physical law includes the absorbing zero start. The discrete spectral
limit is used only in the last corollary. -/
noncomputable section
namespace Unified.Local19
universe v

namespace ShortSquare

variable {K : Law} {k s b α γ A : ℝ}

private def inv32 (ν : FM) : ℝ := (1 + moment ν 1) ^ (-32:ℝ)

private theorem inv_nn (ν : FM) : 0 ≤ inv32 ν :=
  Real.rpow_nonneg (add_nonneg zero_le_one (tail_nonneg ν 1)) _

private theorem inv_le (ν : FM) : inv32 ν ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (tail_nonneg ν 1)) (by norm_num)

private theorem inv_meas : Measurable inv32 :=
  (measurable_const.add (moment_meas zero_lt_one)).pow_const (-32:ℝ)

/-- Pull back the closed event, which contains every strict drop. At
s = 1 its probability is zero for every start with narrow mass ≥ 1. -/
private theorem drop (hk : 0 ≤ k) (hs : s ∈ Ioc (0:ℝ) 1)
    (start : ∀ μ, atStart.{v} K α μ)
    (tail : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : State, 1 ≤ Z x →
      down K t x.val ≤ A * ((1+Z x)/2)^(-32:ℝ))
    (ha : 0 ≤ A) (μ : FM) (hz : 1 ≤ moment μ 1) :
    (full K k s μ).real (narrowTail (moment μ 1)) ≤ A * ((1+moment μ 1)/2)^(-32:ℝ) := by
  have ne : μ ≠ 0 := by
    rintro rfl
    rw [Unified.Local17.Physical.moment_zero] at hz
    exact (not_le_of_gt zero_lt_one) hz
  have p : 1 ≤ s ^ (-k) := by
    simpa using Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (neg_nonpos.mpr hk)
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov start
  have sub : (full K k s μ).real (narrowTail (moment μ 1)) ≤ down K s μ := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),
      map_measureReal_apply (focus_meas _ _ _) (tail_meas _)]
    unfold down
    refine measureReal_mono ?_
    intro ν hν
    change moment (focus s k 0 ν) 1 ≤ moment μ 1 / 2 at hν
    rw [focus_narrow hs.1] at hν
    exact (le_mul_of_one_le_left (tail_nonneg ν s) p).trans hν
  refine sub.trans ?_
  rcases hs.2.eq_or_lt with e|lt
  · subst s
    have notin : μ ∉ {ν : FM | moment ν 1 ≤ moment μ 1/2} := by
      change ¬ moment μ 1 ≤ moment μ 1/2
      linarith
    rw [down,sub_self,Real.toNNReal_zero,(start μ).zero,Measure.real,
      Measure.dirac_apply' _ (measurableSet_le (moment_meas zero_lt_one) measurable_const),
      indicator_of_notMem notin,ENNReal.toReal_zero]
    exact mul_nonneg ha (Real.rpow_nonneg (by linarith) _)
  · exact tail s ⟨hs.1,lt⟩ ⟨μ,ne⟩ hz

private theorem inverse_mean (hk : 0 ≤ k) (hs : s ∈ Ioc (0:ℝ) 1)
    (start : ∀ μ, atStart.{v} K α μ)
    (tail : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : State, 1 ≤ Z x →
      down K t x.val ≤ A * ((1+Z x)/2)^(-32:ℝ))
    (ha : 0 ≤ A) (μ : FM) :
    (∫⁻ ν, ENNReal.ofReal (inv32 ν) ∂full K k s μ) ≤
      ENNReal.ofReal (((1+A) / (2:ℝ)^(-32:ℝ)) * inv32 μ) := by
  let Q := full K k s μ
  let _ : IsProbabilityMeasure Q := ⟨full_mass k μ ((start μ).heat s hs)⟩
  let z := moment μ 1
  let d := ((1+z)/2)^(-32:ℝ)
  have nz : 0 ≤ z := tail_nonneg μ 1
  have nd : 0 ≤ d := by unfold d; positivity
  have i : Integrable inv32 Q := by
    refine (integrable_const (1:ℝ)).mono' inv_meas.aestronglyMeasurable (ae_of_all _ fun ν => ?_)
    rw [Real.norm_of_nonneg (inv_nn ν)]
    exact inv_le ν
  have eq : ((1+A) / (2:ℝ)^(-32:ℝ)) * inv32 μ = (1+A)*d := by
    unfold d
    rw [Real.div_rpow (by positivity : 0 ≤ 1+z) (by norm_num)]
    change (1+A) / (2:ℝ)^(-32:ℝ) * (1+z)^(-32:ℝ) = _
    ring
  rw [eq,← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ inv_nn)]
  apply ENNReal.ofReal_le_ofReal
  rcases lt_or_ge z 1 with low|high
  · have h : 1 ≤ d := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < (1+z)/2) (by linarith : (1+z)/2 ≤ 1) (by norm_num : (-32:ℝ) ≤ 0)
    have j := integral_mono i (integrable_const (1:ℝ)) inv_le
    rw [integral_const,probReal_univ,one_smul] at j
    exact j.trans (h.trans (le_mul_of_one_le_left nd (le_add_of_nonneg_right ha)))
  let E := narrowTail z
  have m : MeasurableSet E := tail_meas _
  have maj (ν : FM) : inv32 ν ≤ d + E.indicator (1 : FM → ℝ) ν := by
    by_cases h : ν ∈ E
    · rw [indicator_of_mem h]
      exact (inv_le ν).trans (le_add_of_nonneg_left nd)
    rw [indicator_of_notMem h,add_zero]
    have lt : z/2 < moment ν 1 := lt_of_not_ge h
    exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+z)/2)
      (by linarith : (1+z)/2 ≤ 1+moment ν 1) (by norm_num)
  have ii : Integrable (E.indicator (1 : FM → ℝ)) Q := (integrable_const (1:ℝ)).indicator m
  have j : (∫ ν, inv32 ν ∂Q) ≤ ∫ ν, d + E.indicator (1 : FM → ℝ) ν ∂Q :=
    integral_mono i ((integrable_const d).add ii) maj
  rw [integral_add (integrable_const d) ii,
    integral_const,probReal_univ,one_smul,integral_indicator_one m] at j
  rw [add_mul,one_mul]
  exact j.trans (add_le_add le_rfl (drop hk hs start tail ha μ high))

private theorem wide_sq (ν : FM) :
    (restoreZero 0 V ν)^2 =
      moment ν 128 ^ (1/2:ℝ) * inv32 ν ^ (1/2:ℝ) := by
  have ny := tail_nonneg ν 128
  have nz := add_nonneg zero_le_one (tail_nonneg ν 1)
  rw [restore_V,wide,inv32,mul_pow,← Real.rpow_mul_natCast ny,
    ← Real.rpow_mul_natCast nz,← Real.rpow_mul nz]
  norm_num

/-- Cauchy–Schwarz directly in the nonnegative integral. No integrability
of the square of the spectral weight is assumed. -/
private theorem square_mean {Q : Measure FM} (μ : FM) {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ey : (∫⁻ ν, ENNReal.ofReal (moment ν 128) ∂Q) ≤ ENNReal.ofReal (B * moment μ 128))
    (ez : (∫⁻ ν, ENNReal.ofReal (inv32 ν) ∂Q) ≤ ENNReal.ofReal (D * inv32 μ)) :
    (∫⁻ ν, ENNReal.ofReal ((restoreZero 0 V ν)^2) ∂Q) ≤
      ENNReal.ofReal ((B ^ (1/2:ℝ) * D ^ (1/2:ℝ)) * (restoreZero 0 V μ)^2) := by
  let f (ν : FM) := ENNReal.ofReal (moment ν 128)
  let g (ν : FM) := ENNReal.ofReal (inv32 ν)
  have mf : Measurable f := (moment_meas (by norm_num : (0:ℝ)<128)).ennreal_ofReal
  have mg : Measurable g := inv_meas.ennreal_ofReal
  have nh : (0:ℝ) ≤ 1/2 := by norm_num
  have eq (ν : FM) : ENNReal.ofReal ((restoreZero 0 V ν)^2) =
      f ν ^ (1/2:ℝ) * g ν ^ (1/2:ℝ) := by
    rw [wide_sq,ENNReal.ofReal_mul (Real.rpow_nonneg (tail_nonneg ν 128) _),
      ← ENNReal.ofReal_rpow_of_nonneg (tail_nonneg ν 128) nh,
      ← ENNReal.ofReal_rpow_of_nonneg (inv_nn ν) nh]
  have pq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq Q pq
    (mf.pow_const (1/2:ℝ)).aemeasurable (mg.pow_const (1/2:ℝ)).aemeasurable
  simp only [Pi.mul_apply,← ENNReal.rpow_mul,show (1/2:ℝ)*2 = 1 by norm_num,ENNReal.rpow_one] at cs
  simp_rw [eq]
  refine cs.trans ((mul_le_mul' (ENNReal.rpow_le_rpow ey nh)
    (ENNReal.rpow_le_rpow ez nh)).trans_eq ?_)
  rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hD, ENNReal.mul_rpow_of_nonneg _ _ nh,
    ENNReal.mul_rpow_of_nonneg _ _ nh, mul_mul_mul_comm]
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hD _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hB _),
    ENNReal.ofReal_rpow_of_nonneg hB nh,ENNReal.ofReal_rpow_of_nonneg hD nh,eq]

end ShortSquare

open ShortSquare
variable {K : Law} {α γ b : ℝ}

/-- Uniform square bound on the entire short interval, for either actual law
and every finite initial measure, including zero. -/
theorem actual_short_squares (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ shortSquares K (powerIndex α γ) b C := by
  let k := powerIndex α γ
  have hk : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans (power_half actual)
  obtain ⟨A,ha,tail⟩ := actual_tail32 actual
  have starts := (actual_states actual).1
  let B := b ^ (-k) * Real.sqrt 128
  let D := (1+A) / (2:ℝ)^(-32:ℝ)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hb.1.le _) (Real.sqrt_nonneg _)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨B ^ (1/2:ℝ) * D ^ (1/2:ℝ), by positivity, ?_⟩
  intro s hs μ
  have ok : s ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le hs.1,hs.2⟩
  refine square_mean μ hB hD ?_ (inverse_mean hk ok starts tail ha μ)
  obtain ⟨iy,ey⟩ := wide_short ((starts μ).heat s ok) ok.1 k
  rw [← ofReal_integral_eq_lintegral_ofReal iy (ae_of_all _ fun ν => tail_nonneg ν 128),ey]
  apply ENNReal.ofReal_le_ofReal
  have ht : 1+127*s ∈ Icc (1:ℝ) 128 := ⟨by linarith [ok.1],by linarith [ok.2]⟩
  unfold B
  rw [mul_assoc]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hb.1 hs.1 (neg_nonpos.mpr hk))
    (wide_time ht μ) (tail_nonneg μ _) (Real.rpow_nonneg hb.1.le _)

/-- The same C controls the average for every discrete spectral limit. -/
theorem actual_short_bound (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ shortSquares K (powerIndex α γ) b C ∧
      ∀ {r θ : ℝ} {F : State → ℝ}, discreteLimit K (powerIndex α γ) b r θ F →
        ∀ s ∈ Icc b 1, ∀ μ : FM, act (full K (powerIndex α γ) s) (restoreZero 0 F) μ ≤
          Real.sqrt C * restoreZero 0 V μ := by
  obtain ⟨C,hC,sq⟩ := actual_short_squares actual hb
  refine ⟨C,hC,sq,?_⟩
  intro r θ F lim
  exact short_bound hb lim (fun s hs μ => ((actual_states actual).1 μ).heat s hs) hC sq

end Unified.Local19
