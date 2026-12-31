import Unified.RegularCoupling
import Unified.FlowMeasurable

/-! Heat forcing from a random finite initial measure. The interior and
integrated bounds are uniform over all probability laws with the mass cap. -/

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

def heatSource {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (ξ : Ω → FiniteMeasure ℝ)
    (D : ℝ≥0) (j : ℝ) :=
  (Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ)).indicator (fun p : ℝ × ℝ =>
    ∫⁻ ω, ENNReal.ofReal |HeatStart.evolve (ξ ω) p.1 p.2| ^ j ∂Q)

private theorem forcing_slice {μ : FiniteMeasure ℝ} {t j : ℝ}
    (ht : 0 < t) (hj : 1 ≤ j) {L : ℕ} (hμ : (μ.mass : ℝ) ≤ L) :
    (∫⁻ x, ENNReal.ofReal |HeatStart.evolve μ t x| ^ j) ≤
      ENNReal.ofReal (t ^ ((-1/2:ℝ)*(j-1))) * (ENNReal.ofReal L ^ (j-1) * ENNReal.ofReal L) := by
  have he : t ^ ((-1/2:ℝ)*(j-1)) = ((Real.sqrt t)⁻¹) ^ (j-1) := by
    rw [Real.rpow_mul ht.le,neg_div,Real.rpow_neg ht.le,Real.sqrt_eq_rpow]
  have h := sub_nonneg.mpr hj
  rw [he,← ENNReal.ofReal_rpow_of_nonneg (by positivity) h,← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ h,← ENNReal.ofReal_mul (by positivity)]
  let A := ENNReal.ofReal ((Real.sqrt t)⁻¹ * L) ^ (j-1)
  have ha : A < ∞ := ENNReal.rpow_lt_top_of_nonneg h ENNReal.ofReal_ne_top
  refine le_trans (b:=∫⁻ x, A * ENNReal.ofReal (HeatStart.evolve μ t x))
    (lintegral_mono fun x => ?_) ?_
  · have hb := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (evolve_mass_le hμ ht le_rfl x)) h
    dsimp only
    conv_lhs => rw [show j = j-1+1 by ring,ENNReal.rpow_add_of_nonneg _ _ h zero_le_one,
      ENNReal.rpow_one]
    exact mul_le_mul' hb (by rw [abs_of_nonneg (HeatStart.nonneg _ _ _)])
  rw [lintegral_const_mul' _ _ ha.ne,← ofReal_integral_eq_lintegral_ofReal
      (HeatStart.integrable μ ht) (ae_of_all _ (HeatStart.nonneg μ t)),
    HeatStart.mass μ ht,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hμ) _

theorem heatSource_bound {D : ℝ≥0} (hD : 0 < D) {j : ℝ} (hj : 1 ≤ j) (hj2 : j ≤ 2)
    (L : ℕ) :
    ∃ (M : ℝ≥0∞) (b : ℝ → ℝ≥0∞), M < ∞ ∧ (∀ δ : ℝ, 0 < δ → b δ < ∞) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ξ : Ω → FiniteMeasure ℝ), Measurable ξ → (∀ᵐ ω ∂Q, ((ξ ω).mass : ℝ) ≤ L) →
      Measurable (heatSource Q ξ D j) ∧ (∫⁻ z, heatSource Q ξ D j z) ≤ M ∧
        ∀ δ : ℝ, 0 < δ → ∀ᵐ z ∂volume, δ ≤ z.1 → z.1 ≤ (D:ℝ) → heatSource Q ξ D j z ≤ b δ := by
  let k := (-1/2:ℝ)*(j-1)
  let A := ENNReal.ofReal L ^ (j-1) * ENNReal.ofReal L
  let B := fun δ : ℝ => ENNReal.ofReal ((Real.sqrt δ)⁻¹ * L) ^ j
  let U := (Ioc (0:ℝ) (D:ℝ)).indicator (fun t => ENNReal.ofReal (t ^ k) * A)
  have ha : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hj) ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  have hj0 := zero_le_one.trans hj
  refine ⟨∫⁻ t, U t,B,?_,fun δ _ => ENNReal.rpow_lt_top_of_nonneg hj0 ENNReal.ofReal_ne_top,?_⟩
  · have hi : IntegrableOn (fun t => t ^ k) (Ioc (0:ℝ) (D:ℝ)) := by
      rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff
        (show (0:ℝ) < D from NNReal.coe_pos.mpr hD)).mpr (by unfold k; linarith)
    unfold U
    rw [lintegral_indicator measurableSet_Ioc,lintegral_mul_const' _ _ ha.ne,
      ← ofReal_integral_eq_lintegral_ofReal hi]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  intro Ω m Q hQ ξ hξ hL
  let f := fun p : (ℝ × ℝ) × Ω =>
    ENNReal.ofReal |HeatStart.evolve (ξ p.2) p.1.1 p.1.2| ^ j
  have hf : Measurable f := by
    have h := Absorption.joint_heat
    unfold Absorption.Joint at h
    have he : Measurable (fun p : (ℝ × ℝ) × Ω => HeatStart.evolve (ξ p.2) p.1.1 p.1.2) :=
      h.comp ((hξ.comp measurable_snd).prodMk measurable_fst)
    simp only [f,← Real.norm_eq_abs]
    exact he.norm.ennreal_ofReal.pow_const _
  have hm : Measurable (heatSource Q ξ D j) :=
    (hf.lintegral_prod_right' (ν:=Q)).indicator (measurableSet_Ioc.preimage measurable_fst)
  refine ⟨hm,?_,?_⟩
  · rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Ioc (0:ℝ) (D:ℝ)
    · have hs : Measurable (fun p : ℝ × Ω => f ((t,p.1),p.2)) :=
        hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      simp [heatSource,ht,U]
      rw [lintegral_lintegral_swap (f:=fun x ω => ENNReal.ofReal |HeatStart.evolve (ξ ω) t x| ^ j) hs.aemeasurable]
      refine le_trans (b:=∫⁻ _ω, ENNReal.ofReal (t ^ k) * A ∂Q) (lintegral_mono_ae ?_) (by simp)
      filter_upwards [hL] with ω hω
      exact forcing_slice ht.1 hj hω
    · simp [heatSource,U,ht]
  intro δ hδ
  refine ae_of_all _ fun z hz ht => ?_
  have hz' : z ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ) := ⟨hδ.trans_le hz,ht⟩
  rw [heatSource,indicator_of_mem hz']
  refine le_trans (b:=∫⁻ _ω, B δ ∂Q) (lintegral_mono_ae ?_) (by simp)
  filter_upwards [hL] with ω hω
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (evolve_mass_le hω hδ hz z.2)) hj0

end Unified.Regular
