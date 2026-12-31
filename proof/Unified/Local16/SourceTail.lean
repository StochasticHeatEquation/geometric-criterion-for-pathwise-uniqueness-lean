import Unified.Local16.ConditionalTail
import Unified.Local16.SharpRate

/-! The specific exponent c₁/c₂ in the stable mass-change proof. -/
open ProbabilityTheory MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

theorem source_tail [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {s t T : ℝ≥0} {B : Set Ω} (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(c₁ a/c₂ a)*z)) * Q B := by
  intro R Z Q L K
  let c := c₁ a / c₂ a
  have h₂ := (log_constants a).1.trans_le (log_constants a).2
  have hc : 0 < c := div_pos (log_constants a).1 h₂
  have hc₁ : c ≤ 1 := (div_le_one h₂).mpr (log_constants a).2
  have hf : Continuous (fun η : ℝ => exp (-η*z)) := by fun_prop
  have hl := ENNReal.tendsto_ofReal ((hf.tendsto c).mono_left
    (nhdsWithin_le_nhds (s := Iio c)))
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const (b := Q B) hl
    (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')) ?_
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds]
    with η hη hη₀
  have hη₁ : η < 1 := lt_of_lt_of_le hη hc₁
  have hp := mul_lt_mul_of_pos_left ((lt_div_iff₀ h₂).mp (show η < c from hη))
    (show 0 < η from hη₀)
  have hq : 0 < 1-η := sub_pos.mpr hη₁
  have hq' : 1-η < 1 := sub_lt_self _ hη₀
  have hr : (1-(1-η)) * (c₁ a/2) < fracRate a (1-η) :=
    lt_of_lt_of_le (by linarith) (sharp_rate a hq hq')
  have h := tail_of_rate ha hA hξ hγ hx hy ho hd he hst ht hb hq hq' hr z
  rw [show 1-(1-η) = η by ring] at h
  exact h

end Unified.Local16
