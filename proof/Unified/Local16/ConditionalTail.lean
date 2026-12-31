import Unified.Local16.TailTransfer
import Unified.Local16.LogLocal

/-! The conditional lower-tail estimate with an index-only parameter.
The test is for every event of the original sigma algebra at s. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def tailExponent (a : Index) : ℝ := 1 - (fracRate_exists a).choose

theorem tailExponent_pos (a : Index) : 0 < tailExponent a :=
  sub_pos.mpr (fracRate_exists a).choose_spec.2.1

theorem tail_of_rate [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : (1-q) * (c₁ a/2) < fracRate a q) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * Q B := by
  intro R Z Q L K
  let M := fun r ω => massDifference X Y ω r
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hm : Martingale M F P := mass_difference_martingale hA hx hy hu hv
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hz : Martingale Z F P := ratio_martingale hA hx hy hu hv d
  have hdis : Dissipates F P (powerMass M q) (fracCost a q R) :=
    fun _ _ h _ hB => fraction_balance ha hA hξ hγ hx hy ho hq hq' h hB
  refine tail_transfer hq hq' hr hd (fun r => (hm.1 r).measurable) hn hz
    (relative_driver_pred ha hx hy) hdis hst ht hb z ?_
  filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hpos hfin
  obtain ⟨b,hb',hl⟩ := hpos
  exact ⟨hb'.trans_le (hl _ (hst.trans ht)).1,hb'.trans_le (hl _ ht).1,
    (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hfin.1⟩

theorem conditional_tail [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-tailExponent a*z)) * Q B := by
  obtain ⟨hq,hq',hr⟩ := (fracRate_exists a).choose_spec
  exact tail_of_rate ha hA hξ hγ hx hy ho hd he hst ht hb hq hq' hr z

end Unified.Local16
