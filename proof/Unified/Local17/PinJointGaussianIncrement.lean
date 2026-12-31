/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/GaussianIncrement.lean. -/
import Unified.Local17.PinJointPower

open MeasureTheory Filter Set Unified Translation G17Closed.Conditional
open scoped Topology NNReal ENNReal
noncomputable section
namespace G17Closed.Joint

theorem gaussian_weight {s γ : ℝ} (hs : 0 < s) (hg : 0 < γ) :
    (1 + s^(-(1/2:ℝ)))^(2*γ) ≤ (2:ℝ)^(2*γ) * weight γ s := by
  let b := s^(-(1/2:ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  have h : 1 + b ≤ 2 * max 1 b := by linarith [le_max_left (1:ℝ) b,le_max_right (1:ℝ) b]
  apply (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 2*γ)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold weight
  rcases le_total b 1 with h'|h'
  · rw [max_eq_left h',Real.one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h']
    unfold b
    rw [← Real.rpow_mul hs.le,show -(1/2:ℝ)*(2*γ) = -γ by ring]
    exact le_add_of_nonneg_left zero_le_one

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem normalized_power {q K s : ℝ} (hq : 2 ≤ q) (hg : 0 < γ) (hg' : γ < 1)
    (hs : 0 < s) (hk : 0 ≤ K) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (h : (∫⁻ ω, f ω^q ∂P)^(1/q : ℝ) ≤ ENNReal.ofReal (K*(1+s^(-(1/2:ℝ))))) :
    (∫⁻ ω, (f ω^(2*γ) / ENNReal.ofReal (weight γ s))^(q/2) ∂P) ≤
      ENNReal.ofReal (K^(2*γ) * (2:ℝ)^(2*γ)) ^ (q/2) := by
  let W := ENNReal.ofReal (weight γ s)
  have hq' : 0 < q := by linarith
  have hp : 0 < q/2 := by positivity
  have h₁ := prob_power (P:=P) hg hg'.le (hf.pow_const q)
  have h₂ : (∫⁻ ω, f ω^q ∂P)^γ ≤
      (ENNReal.ofReal (K^(2*γ) * (2:ℝ)^(2*γ)) * W) ^ (q/2) := by
    have hh := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 2*γ)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hk (by positivity)] at hh
    have h₃ := hh.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (gaussian_weight hs hg) (Real.rpow_nonneg hk _)))
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)] at h₃
    have h₄ := ENNReal.rpow_le_rpow h₃ hp.le
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul, show 1/q*(2*γ*(q/2)) = γ by field_simp] at h₄
    exact h₄
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp.le,← ENNReal.rpow_mul,show 2*γ*(q/2)=q*γ by ring,
    ENNReal.rpow_mul _ q γ,div_eq_mul_inv]
  rw [lintegral_mul_const _ ((hf.pow_const q).pow_const γ),← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le] at h₂
  exact h₁.trans h₂

theorem gaussian_clock (path : Paths.PathData P F 2 μ X u)
    {t C q : ℝ} (ht : 0 < t) (hg : 1 / 2 ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C) (hq : 2 ≤ q)
    {J : Mild.Test → Ω → ℝ}
    (op : ∀ s ∈ Ioc 0 t, Mild.Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling 2 γ) γ q C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x z,
      (∫⁻ ω, incrementClock u 2 γ t x z ω ^ (q/2) ∂P) ^ (1/(q/2) : ℝ) ≤
        ENNReal.ofReal (D * |x-z|) := by
  obtain ⟨K,hK,h⟩ := predictable_of_smoothed path ht (by norm_num) le_rfl hg hg' hc
    (Or.inr ⟨rfl,hq⟩) op bound
  have hg0 : 0 < γ := by linarith
  let D := K^(2*γ) * (2:ℝ)^(2*γ)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D * |endpointC t γ|,by positivity, fun x z => ?_⟩
  let W := fun p : ℝ × ℝ => ENNReal.ofReal (weight γ p.1)
  have hm : Measurable W := by unfold W weight; fun_prop
  let L := fun p => kernelPower 2 t x z p * W p
  have hl : Measurable L := (measurable_kernelPower _ _ _ _).mul hm
  let ν := (boxMeasure t).withDensity L
  have hn : ν univ ≤ ENNReal.ofReal (|endpointC t γ| * |x-z|) := by
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (weighted_kernel (by norm_num) (weighted_two ht hg0.le hg' x z)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hn ENNReal.ofReal_lt_top⟩
  let f := fun (ω : Ω) (p : ℝ × ℝ) => (u p.1.toNNReal ω p.2 : ℝ≥0∞)
  have hf : Measurable (Function.uncurry f) :=
    ((predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)).coe_nnreal_ennreal
  let g := fun ω p => f ω p ^ (2*γ) / W p
  have hgm : Measurable (Function.uncurry g) := (hf.pow_const _).div (hm.comp measurable_snd)
  have hs : ∀ᵐ p ∂boxMeasure t, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono fun _ hp => hp.1
  have he (ω) : incrementClock u 2 γ t x z ω = ∫⁻ p, g ω p ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hl
      (show Measurable (g ω) from hgm.comp (measurable_const.prodMk measurable_id))]
    apply lintegral_congr_ae
    filter_upwards [hs] with p hp
    change _ = kernelPower 2 t x z p * W p * (f ω p ^ (2*γ) / W p)
    rw [mul_assoc, ENNReal.mul_div_cancel (show W p ≠ 0 from
      ENNReal.ofReal_ne_zero_iff.mpr (by unfold weight; positivity)) ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [mul_assoc,ENNReal.ofReal_mul hd]
  apply le_trans _ (mul_le_mul_right hn _)
  apply integrated_power ν (by linarith : 1 ≤ q/2) g hgm
  apply (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous (boxMeasure t) L))
  filter_upwards [hs,h] with p hp h'
  exact normalized_power hq hg0 hg' hp hK (f:=fun ω => f ω p)
    (hf.comp (measurable_id.prodMk measurable_const)) (h'.2 rfl)

/-- Noise-clock input for the difference integral, with the same constant
for all pairs of spatial points. -/
def IncrementMoment (P : Measure Ω) (u : Paths.Field Ω) (a γ t q B : ℝ)
    (S : ℝ → Ω → ℝ) : Prop :=
  ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
    ENNReal.ofReal B * (∫⁻ ω, incrementClock u a γ t x z ω ^ (q/a) ∂P) ^ (1/q : ℝ)

theorem gaussian_increments (path : Paths.PathData P F 2 μ X u)
    {t C q B : ℝ} (ht : 0 < t) (hg : 1 / 2 ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C) (hq : 2 ≤ q)
    {J : Mild.Test → Ω → ℝ}
    (op : ∀ s ∈ Ioc 0 t, Mild.Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling 2 γ) γ q C)
    (S : ℝ → Ω → ℝ) (hb : 0 ≤ B) (hn : IncrementMoment P u 2 γ t q B S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (L * |x-z|^(1/2:ℝ)) := by
  obtain ⟨D,hd,hA⟩ := gaussian_clock path ht hg hg' hc hq op bound
  let A := fun x z => (∫⁻ ω, incrementClock u 2 γ t x z ω ^ (q/2) ∂P) ^ (1/(q/2) : ℝ)
  refine ⟨B * D^(1/2:ℝ), by positivity,
    clock_to_increment (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/2) hd hb S A ?_ ?_⟩
  · intro x z
    simpa [A] using hA x z
  · intro x z
    unfold A
    rw [← ENNReal.rpow_mul,show (1/(q/2))*(1/2) = 1/q by ring]
    exact hn x z

theorem stable_increments_of_moment {α : ℝ} (path : Paths.PathData P F α μ X u)
    {t C H B q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α < 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hH : 0 < H) (hH' : H < min 1 ((3-α)/α))
    {J : Mild.Test → Ω → ℝ}
    (op : ∀ s ∈ Ioc 0 t, Mild.Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling α γ) γ (α*γ) C)
    (S : ℝ → Ω → ℝ) (hb : 0 ≤ B) (hq : 1 ≤ q) (hqa : q < α)
    (hn : IncrementMoment P u α γ t q B S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z, eLpNorm (fun ω => S x ω - S z ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (L * |x-z|^H) := by
  apply stable_increments path ht ha ha' hg hg' hc hH hH' op bound S hb hq hqa
  intro x z
  have hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  have hm : Measurable (incrementClock u α γ t x z) :=
    (((measurable_kernelPower α t x z).comp measurable_snd).mul
      (hu.coe_nnreal_ennreal.pow_const (α*γ))).lintegral_prod_right
  have ha0 := zero_lt_one.trans ha
  have hq0 := zero_lt_one.trans_le hq
  have h := prob_power (P:=P) (by positivity : 0 < q/α) ((div_le_one ha0).mpr hqa.le) hm
  apply (hn x z).trans
  apply mul_le_mul_right
  apply (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/q)).trans_eq
  rw [← ENNReal.rpow_mul,show q/α*(1/q) = 1/α by field_simp]

end G17Closed.Joint
