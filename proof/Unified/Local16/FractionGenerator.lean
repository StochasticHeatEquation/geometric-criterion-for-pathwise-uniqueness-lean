import Unified.Local16.FractionSource
import Unified.Local16.RegularRoot

/-! Conditional fractional power balance under the original law. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem fraction_generator [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    {s t : ℝ≥0} {B : Set Ω} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let M := fun r ω => massDifference X Y ω r
    ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M s ω)^q) ∂P) =
      ENNReal.ofReal (fracNorm q) * (∫⁻ ω in B, ENNReal.ofReal ((M t ω)^q) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, fracPrice a q (leftGap X Y (r,ω)) *
        ENNReal.ofReal (f (r,ω)).toReal ∂P ∂timeMeasure := by
  intro f M
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu)
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hme (r) := (hm.1 r).measurable.mono (F.le r) le_rfl
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred (Z := M) (F := F) (fun r => (hm.1 r).measurable)).mono
      (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hi := positive_gap_equation hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable f :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hs (r) := mix_fraction hq hq' (P := P.restrict B) (hme r)
    (ae_restrict_of_ae (hn.mono fun _ h => h r))
  have hj : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (1 - exp (-(z.1*M t z.2)))) := by
    have h' := hme t
    fun_prop
  have hk : Measurable (fun c => fracWt q c * ∫⁻ ω in B,
      ENNReal.ofReal (1 - exp (-(c*M t ω))) ∂P) :=
    (show Measurable (fracWt q) by unfold fracWt; fun_prop).mul hj.lintegral_prod_right'
  rw [← hs t,← hs s,← frac_source a q hl hf,← lintegral_add_left hk]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have hn' : ∀ᵐ ω ∂P.restrict B, 0 ≤ M s ω ∧ 0 ≤ M t ω :=
    ae_restrict_of_ae (hn.mono fun _ h => ⟨h s,h t⟩)
  have h := complement_mean (le_of_lt hc) (hme s) (hme t) hn'
    (gap_generator hA hξ hp.le hγ.2.le hx hy ho (le_of_lt hc) hst hB)
  rw [h,mul_add]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (leftGap_fixed hξ hγ hx hy ho
    ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1))] with ω hw
  rw [hw]
  rfl

end Unified.Local16
