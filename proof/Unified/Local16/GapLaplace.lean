import Unified.Local16.PositiveGap

/-! A bounded family of true exponential martingales for the mass gap
under the original law. The absolute clock here is not the relative clock. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ c : ℝ}

def gapTransform (a : Index) (H : Ω → ℝ≥0 → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ)
    (c : ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (-(c * I t ω) - c ^ a.val * (amplitudeClock a H 0 t ω).toReal)

theorem gap_laplace [F.IsComplete P] [F.IsRightContinuous]
    (hA : Bornology.IsBounded A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (hc : 0 ≤ c) :
    let Z := gapTransform a (positiveGap A ξ γ u v) (gapNoise X Y μ ν) c
    Martingale Z F P ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < Z t ω ∧ Z t ω ≤ Real.exp (c * ((μ.mass : ℝ) - (ν.mass : ℝ)))) ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B → (∫ ω in B, Z t ω ∂P) = P.real B := by
  intro Z
  let H := positiveGap A ξ γ u v
  let I := gapNoise X Y μ ν
  let d := (μ.mass : ℝ) - (ν.mass : ℝ)
  have hi : Compensated D (driver H) I := positive_gap_equation hA hξ hγ hg hx hy ho
  have hh (ω s y) : 0 ≤ H ω s y := le_max_right ..
  have hn (z) : 0 ≤ c * driver H z := mul_nonneg hc (mul_nonneg (hh _ _ _) (le_max_right ..))
  have hb : ∀ᵐ ω ∂P, ∀ t, -(c * I t ω) ≤ c*d := by
    filter_upwards [ratio_nonneg ho zero_lt_one] with ω hw t
    have h : 0 ≤ massDifference X Y ω t := by simpa only [ratio,div_one] using hw t
    change -(c * (massDifference X Y ω t - d)) ≤ c*d
    rw [mul_sub,neg_sub]
    exact sub_le_self _ (mul_nonneg hc h)
  let L := Laplace.density a (fun z => c * driver H z) (fun t ω => c * I t ω)
  obtain ⟨hm,h₀⟩ := bounded_laplace (hi.mul c) hn hb
  have he (t) : L t =ᵐ[P] Z t := by
    filter_upwards [driver_area hc hh (signed_driver_section hi.predictable) (hi.mul c) t]
      with ω hw
    exact congrArg (fun r => Real.exp (-(c * I t ω) - r)) hw
  have ha (t) : Measurable[F t] (Z t) := by
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq ((hm.1 t).measurable hS) (μ := P)
    filter_upwards [he t] with ω hw
    change Z t ω ∈ S ↔ L t ω ∈ S
    rw [hw]
  refine ⟨hm.congr (fun t => (ha t).stronglyMeasurable) he,?_,?_⟩
  · filter_upwards [hb] with ω hw t
    exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr ((sub_le_self _
      (mul_nonneg (Real.rpow_nonneg hc _) ENNReal.toReal_nonneg)).trans (hw t))⟩
  · intro t B hB
    exact (integral_congr_ae (ae_restrict_of_ae (he t).symm)).trans (h₀ t B hB)

end Unified.Local16
