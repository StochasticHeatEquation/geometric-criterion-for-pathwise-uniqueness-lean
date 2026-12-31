import Unified.Local16.SecondLimit
import Unified.Local16.LogLocal

/-! Conditional upper bound for the variance of the actual compensated
logarithm, without a priori square integrability of the clock. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem log_second [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    MemLp (fun ω => L t ω - L s ω) 2 (Q.restrict B) ∧
    (∫ ω in B, (L t ω - L s ω)^2 ∂Q) ≤ c₂ a * ∫ ω in B, K t ω - K s ω ∂Q := by
  intro R Z Q L K
  let M := fun r ω => massDifference X Y ω r
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hm : Martingale M F P := mass_difference_martingale hA hx hy hu hv
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hz : Martingale Z F P := ratio_martingale hA hx hy hu hv d
  obtain ⟨hq,hL,_,hi,_⟩ := log_martingale ha hA hξ hγ hx hy ho hd he T
  have : IsProbabilityMeasure Q := hq
  have hs := hst.trans ht
  have hil (r) (hr : r ≤ T) : Integrable (L r) Q := by
    simpa only [min_eq_left hr] using hL.integrable r
  have heq : (∫ ω in B, L t ω - L s ω ∂Q) = 0 := by
    rw [integral_sub (hil t ht).integrableOn (hil s hs).integrableOn,sub_eq_zero]
    simpa only [min_eq_left hs,min_eq_left ht] using (hL.setIntegral_eq hst hb).symm
  refine second_limit ((hil t ht).sub (hil s hs)).integrableOn
    ((hi t ht).sub (hi s hs)).integrableOn heq ?_
  intro η hη hη'
  let q := 1 - η
  have hq₁ : 0 < q := sub_pos.mpr hη'
  have hq₂ : q < 1 := sub_lt_self _ hη
  have hdis : Dissipates F P (powerMass M q) (fracCost a q R) :=
    fun _ _ h _ hB => fraction_balance ha hA hξ hγ hx hy ho hq₁ hq₂ h hB
  have hgood : ∀ᵐ ω ∂Q, 0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞ := by
    filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
      relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hpos hfin
    obtain ⟨b,hb',hl⟩ := hpos
    exact ⟨hb'.trans_le (hl _ hs).1,hb'.trans_le (hl _ ht).1,
      (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hfin.1⟩
  have h := damped_transfer hq₁ hq₂ hd (fun r => (hm.1 r).measurable) hn hz
    (relative_driver_pred ha hx hy) hdis hst ht hb hgood
  rw [Measure.restrict_apply_univ]
  simp only [show 1-q = η by unfold q; ring] at h
  exact h

end Unified.Local16
