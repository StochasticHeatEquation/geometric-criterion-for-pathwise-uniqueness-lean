import Unified.Local16.EntropyMix
import Unified.Local16.MassProject
import Unified.Local16.RegularRoot

/-! Conditional entropy generator on the original filtration. At each
deterministic positive time the gap agrees with its predictable left value. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s t : ℝ≥0} {B : Set Ω}

def leftGap (X Y : Paths.Process Ω) (z : ℝ≥0 × Ω) :=
  (upperLeft (fun r ω => massDifference X Y ω r) z).toReal

theorem leftGap_fixed [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, leftGap X Y (t,ω) = massDifference X Y ω t := by
  filter_upwards [ratio_paths hx hy 1,ratio_fixed hξ hγ hx hy ho 1 t ht,ratio_nonneg ho zero_lt_one]
    with ω hc he hn
  simp only [ratio,div_one] at hc he hn
  rw [leftGap,upperLeft_eq hc ht,he,ENNReal.toReal_ofReal (hn t)]

theorem entropy_generator [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) :
    let f := powerRate a (positiveGap A ξ γ u v)
    let M := fun r ω => massDifference X Y ω r
    (∫⁻ ω in B, ENNReal.ofReal (entropy (M t ω)) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (entropy (M s ω)) ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, entropyPrice a (leftGap X Y (r,ω)) *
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
  have hf : Measurable f :=
    (rate_predictable a (positive_gap_equation hA hξ hp.le hγ.2.le hx hy ho).predictable).mono
      (SheTheorem.predictable_le_ambient F) le_rfl
  have hs (r) := mix_entropy (P := P.restrict B) (hme r)
    (ae_restrict_of_ae (hn.mono fun _ h => h r))
  have hj : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (remainderTest (M s z.2) z.1)) := by
    have h' := hme s
    unfold remainderTest
    fun_prop
  have hk : Measurable (fun c => wt c * ∫⁻ ω in B, ENNReal.ofReal (remainderTest (M s ω) c) ∂P) :=
    (show Measurable wt by unfold wt; fun_prop).mul hj.lintegral_prod_right'
  rw [← hs t,← hs s,← mix_price a hl hf,← lintegral_add_left hk]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  have h := center_generator hm hn (le_of_lt hc) hst hB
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
