import Unified.Local16.ExactSecond
import Unified.Local16.ClockPast

/-! Predictable bracket of the actual log martingale. It is characterized
by a continuous predictable increasing process starting at zero and the
martingale property of the square minus that process. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_bracket [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    let H := fun r ω => c₂ a * (amplitudeClock a R 0 (min r T) ω).toReal
    IsProbabilityMeasure Q ∧ Martingale L F Q ∧ (∀ᵐ ω ∂Q, L 0 ω = 0) ∧
      (∀ t, MemLp (L t) 2 Q) ∧ (∀ ω, H 0 ω = 0) ∧
      Measurable[F.predictable] (fun p : ℝ≥0 × Ω => H p.1 p.2) ∧
      (∀ᵐ ω ∂Q, Continuous (fun t => H t ω) ∧ Monotone (fun t => H t ω)) ∧
      Martingale (fun t ω => (L t ω)^2 - H t ω) F Q := by
  intro R Z Q L H
  let V := driftCorrected a Z R
  let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hz : Martingale Z F P := ratio_martingale hA hx hy hu hv d
  have hR := relative_driver_pred ha hx hy
  have hk := clock_adapted hR a
  obtain ⟨hq,hm,h₀,hi,_⟩ := log_martingale ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have h₂ : ∀ t, MemLp (L t) 2 Q := log_two ha hA hξ hγ hx hy ho hd he T
  refine ⟨hq,hm,by simpa [L] using h₀,h₂,?_,?_,?_,?_⟩
  · intro ω
    simp [H,amplitudeClock]
  · exact measurable_const.mul (clock_past hR a T).ennreal_toReal
  · have hf : Measurable (powerRate a R) :=
      (rate_predictable a hR).mono (SheTheorem.predictable_le_ambient F) le_rfl
    filter_upwards [relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hw
    refine ⟨continuous_const.mul (cum_continuous (T := T) (f := fun r => powerRate a R (r,ω))
      (hf.comp measurable_prodMk_right) hw.1),?_⟩
    intro s t hst
    apply mul_le_mul_of_nonneg_left _ ((log_constants a).1.le.trans (log_constants a).2)
    have hfin : amplitudeClock a R 0 (min t T) ω < ∞ :=
      (lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right ..))).trans_lt hw.1
    exact ENNReal.toReal_mono hfin.ne (lintegral_mono_set
      (Ioc_subset_Ioc_right (min_le_min hst le_rfl)))
  · let Y := fun t ω => (V t ω)^2 - c₂ a * K t ω
    have had : Adapted F V := fun t =>
      (hz.1 t).measurable.log.sub (measurable_const.mul (hk t).ennreal_toReal)
    have hY : Adapted F Y := fun t =>
      ((had t).pow_const 2).sub (measurable_const.mul (hk t).ennreal_toReal)
    have hl (t) (ht : t ≤ T) : Integrable (fun ω => (V t ω)^2) Q := by
      have h : MemLp (V t) 2 Q := by simpa only [L,min_eq_left ht] using h₂ t
      exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    have hd' (t) (ht : t ≤ T) : Integrable (fun ω => c₂ a * K t ω) Q := (hi t ht).const_mul _
    refine horizon_martingale hY (fun t ht => (hl t ht).sub (hd' t ht)) ?_
    intro s t hst ht B hB
    have hs := hst.trans ht
    have hj := mg_square hm (h₂ s) (h₂ t) hst hB
    simp only [min_eq_left hs,min_eq_left ht] at hj
    have hj' : (∫ ω in B, (V t ω)^2 ∂Q) - (∫ ω in B, (V s ω)^2 ∂Q) =
        c₂ a * ∫ ω in B, K t ω - K s ω ∂Q :=
      hj.symm.trans (exact_second ha hA hξ hγ hx hy ho hd he hst ht hB)
    rw [integral_sub (show Integrable (K t) (Q.restrict B) from (hi t ht).integrableOn)
      (show Integrable (K s) (Q.restrict B) from (hi s hs).integrableOn),mul_sub] at hj'
    unfold Y
    rw [integral_sub (hl t ht).integrableOn (hd' t ht).integrableOn,
      integral_sub (hl s hs).integrableOn (hd' s hs).integrableOn,integral_const_mul,integral_const_mul]
    linarith

end Unified.Local16
