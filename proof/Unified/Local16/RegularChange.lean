import Unified.Local16.RegularRoot
import Unified.Local16.MassCompensator

/-! Stable regularization on a fixed bounded Borel spatial set. The input
is the pair of weak equations on the original filtration, with a common
marked PRM, simultaneous order, and a positive initial mass difference. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
  Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem regularized_mass_change (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let R := relative A ξ γ X Y u v
    Martingale Z F P ∧ (∀ᵐ ω ∂P, Z 0 ω = 1 ∧ ∀ t, 0 ≤ Z t ω) ∧
    IsProbabilityMeasure Q ∧ (∀ B, MeasurableSet[F 0] B → Q B = P B) ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
      b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    (∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B) ∧
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => R p.1.2 p.1.1 p.2) ∧
    (∀ ω s y, 0 ≤ R ω s y) ∧
    (∀ᵐ ω ∂Q, amplitudeClock a R 0 T ω < ∞ ∧
      ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1 + p.2.2 * R ω p.1 p.2.1)) ∧
    ∀ k : Ω × Point → ℝ, MarkedPredictable F k → (∀ z, k z = 0 ∨ k z = 1) →
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal ((1 + p.2.2 * R ω p.1 p.2.1) * k (ω,p))
          ∂intensity a ∂Q := by
  intro Z Q R
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := lower_root hξ hγ hx hy ho hu
  have hm := ratio_martingale hA hx hy hu hv d
  have hn := ratio_nonneg ho hd
  have h₀ := ratio_initial hx hy hd he
  obtain ⟨hq,hp,hb⟩ := mass_bias hA hx hy hu hv ho hd he T
  exact ⟨hm,h₀.and hn,hq,fun _ => Bias.original hm hn h₀ T,hp,hb,relative_pred ha hx hy,
    relative_nonneg,relative_under_bias hA hξ hγ hx hy hu ho hd he T,
    fun _ => mass_compensator ha hA hξ hγ hx hy hu ho hd he T⟩

end Unified.Local16
