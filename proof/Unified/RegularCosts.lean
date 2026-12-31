import Unified.RegularInterior
import Unified.RegularTranslate

/-! Early times need only the stopped total energy. Late times use
the interior bound with the integrable translated heat difference. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open HeatStart Shift.Endpoint
variable {D T : ℝ≥0} {x z ε δ H : ℝ} {n : ℕ}


def deltaWeight (D : ℝ≥0) (a H x z ε : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal |(onTime D (MildKernel.φ ((D:ℝ)+ε) x) -
    onTime D (MildKernel.φ ((D:ℝ)+ε) z)) (p.1.toNNReal,p.2) / |x-z|^H| ^ a

theorem dist_scale (h : |x-z| ∈ Ioc (0:ℝ) 1) (hH : H ≤ 1) :
    |x-z| ≤ |x-z| ^ H := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h.1 h.2 hH

theorem early {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ∈ Icc ((D:ℝ)/2) ((D:ℝ)+1), ∀ x z : ℝ,
      |heatKernel r x - heatKernel r z| ≤ C * |x-z|)
    (ha : 0 ≤ a) (hH : H ≤ 1)
    (hx : |x-z| ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioc (0:ℝ) (D:ℝ)) (hs : p.1 ≤ (D:ℝ)/2) :
    deltaWeight D a H x z ε p ≤ ENNReal.ofReal C ^ a := by
  have ht : p.1.toNNReal ∈ Ioc 0 D :=
    ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  simp only [deltaWeight,Pi.sub_apply,onTime,indicator_of_mem ht,MildKernel.φ,
    Real.coe_toNNReal _ hp.1.le]
  apply ENNReal.rpow_le_rpow _ ha
  apply ENNReal.ofReal_le_ofReal
  have hd := Real.rpow_pos_of_pos hx.1 H
  rw [abs_div,abs_of_pos hd, div_le_iff₀ hd]
  refine (hb _ ⟨by linarith [he.1],by linarith [he.2,hp.1]⟩ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (dist_scale hx hH) hC

theorem start_difference (hD : 0 < D) (hH : H ≤ 1) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x z ε : ℝ), |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
    ∀ μ : FiniteMeasure ℝ, (μ.mass : ℝ) ≤ n →
      |(evolve μ ((D:ℝ)+ε) x - evolve μ ((D:ℝ)+ε) z) / |x-z|^H| ≤ L := by
  have hd := NNReal.coe_pos.mpr hD
  obtain ⟨C,hC,hb⟩ := heat_lip hd (le_add_of_nonneg_right zero_le_one)
  refine ⟨n*C, by positivity,fun x z ε hx he μ hμ => ?_⟩
  have ht := add_pos hd he.1
  have hr : (D:ℝ)+ε ∈ Icc (D:ℝ) ((D:ℝ)+1) :=
    ⟨le_add_of_nonneg_right he.1.le,add_le_add le_rfl he.2⟩
  have hh := Real.rpow_pos_of_pos hx.1 H
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,evolve,evolve,
    ← integral_sub (slice_integrable μ ht x) (slice_integrable μ ht z),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((slice_integrable μ ht x).sub (slice_integrable μ ht z)).norm
    (integrable_const (C * |x-z|)) (fun y => ?_)).trans ?_)
  · simpa only [Real.norm_eq_abs,Pi.sub_apply,sub_sub_sub_cancel_right] using
      hb _ hr (x-y) (z-y)
  rw [integral_const,smul_eq_mul,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,
    mul_assoc]
  exact mul_le_mul hμ (mul_le_mul_of_nonneg_left (dist_scale hx hH) hC)
    (by positivity) (by positivity)


variable [IsProbabilityMeasure P]

theorem delta_clock (hu : Paths.PredictableField F.predictable u)
    (hj : 0 ≤ j) (hτ : IsStoppingTime F (limitStop ξ u j n))
    (hD : 0 < D) (ha : 1 < a) (hH : 0 < H) (hH' : H < min 1 ((3-a)/a))
    {A : ℝ≥0∞} (hA : A < ∞)
    (h : ∀ᵐ p ∂volume, (D:ℝ)/2 ≤ p.1 → p.1 ≤ (D:ℝ) →
      moment P (limitStop ξ u j n) u j p ≤ A) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (x z ε : ℝ), |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
      (∫⁻ p, deltaWeight D a H x z ε p * moment P (limitStop ξ u j n) u j p
        ∂spaceTime D) ≤ B := by
  have hd := NNReal.coe_pos.mpr hD
  obtain ⟨C,hC,hb⟩ := heat_lip (half_pos hd) (show (D:ℝ)/2 ≤ (D:ℝ)+1 by linarith)
  obtain ⟨K,hK,hk⟩ := delta_mass hD ha hH hH'
  let E := ENNReal.ofReal C ^ a
  let M := moment P (limitStop ξ u j n) u j
  have hm : Measurable M := moment_measurable hu hτ _
  have hf : (∫⁻ p, M p ∂spaceTime D) ≤ n := by
    rw [Conv.spaceTime_eq,← lintegral_indicator (measurableSet_Ioc.preimage measurable_fst)]
    exact limitStop_bound hu hj hτ D
  have ha0 := (zero_lt_one.trans ha).le
  have hE : E < ∞ := ENNReal.rpow_lt_top_of_nonneg ha0 ENNReal.ofReal_ne_top
  refine ⟨E*n+A*K,ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hE (by simp),
    ENNReal.mul_lt_top hA hK⟩, fun x z ε hx he => ?_⟩
  let W := deltaWeight D a H x z ε
  have hw : (∫⁻ p, W p ∂spaceTime D) ≤ K := hk x z ε hx.1 he
  refine le_trans (b:=∫⁻ p, E*M p+A*W p ∂spaceTime D) (lintegral_mono_ae ?_) ?_
  · rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),
      ae_restrict_of_ae h] with p hp hp'
    rcases le_total p.1 ((D:ℝ)/2) with hl|hl
    · exact le_add_right (mul_le_mul_left (early hC hb ha0
        (hH'.le.trans (min_le_left _ _)) hx he hp hl) _)
    · rw [mul_comm]
      exact le_add_left (mul_le_mul_left (hp' hl hp.2) _)
  rw [lintegral_add_left (show Measurable (fun p => E*M p) from measurable_const.mul hm),lintegral_const_mul _ hm,
    lintegral_const_mul' _ _ hA.ne]
  exact add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hw _)

def IncrementBound (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (D : ℝ≥0) (a j q H : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (x z ε : ℝ), |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
    (∫⁻ ω in {ω | (D : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |((evolve (X D ω) ε x - evolve (X D ω) ε z) -
        (evolve (ξ ω) ((D:ℝ)+ε) x - evolve (ξ ω) ((D:ℝ)+ε) z)) / |x-z|^H| ^ q ∂P) ≤
      C * (1 + ∫⁻ p, deltaWeight D a H x z ε p * moment P τ u j p ∂spaceTime D)

end Unified.Regular
