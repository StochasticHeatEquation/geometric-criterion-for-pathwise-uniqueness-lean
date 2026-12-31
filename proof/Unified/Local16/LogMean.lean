import Unified.Local16.RealProjection

/-! Conditional mean of log D at every pair of deterministic times.
The clock increment is computed from the original relative driver. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem log_mean [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    (∫ ω in B, log (Z t ω) ∂Q) = (∫ ω in B, log (Z s ω) ∂Q) +
      c₁ a * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal := by
  intro R Z Q
  let M := fun r ω => massDifference X Y ω r
  let H := fun r ω => ENNReal.ofReal (entropy (M r ω))
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm : Martingale M F P :=
    mass_difference_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu)
  have hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω := by
    simpa only [ratio,div_one,M] using ratio_nonneg ho zero_lt_one
  have hf (r) : (∫⁻ ω, H r ω ∂P) < ∞ := entropy_finite ha hA hξ hp hγ.2 hx ho r
  have hl (r) (hr : r ≤ T) (hb : MeasurableSet[F r] B) :
      d * (∫ ω in B, log (Z r ω) ∂Q) = (∫⁻ ω in B, H r ω ∂P).toReal -
        (log d - 1)*(∫ ω in B, M r ω ∂P) - P.real B :=
    project_log_mean hm hn hd hr hb (hf r)
  obtain ⟨heq,hfin⟩ := entropy_balance ha hA hξ hγ hx hy ho hd he hst ht hB
  have hs : (∫⁻ ω in B, H s ω ∂P) < ∞ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (hf s)
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hs.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (log_constants a).1.le,ENNReal.toReal_ofReal hd.le] at h
  apply mul_left_cancel₀ hd.ne'
  rw [mul_add,hl t ht (F.mono hst _ hB),hl s (hst.trans ht) hB,hm.setIntegral_eq hst hB]
  change (∫⁻ ω in B, H t ω ∂P).toReal = (∫⁻ ω in B, H s ω ∂P).toReal +
    c₁ a * (d * (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q).toReal) at h
  rw [h]
  ring

theorem clock_adapted {R : Ω → ℝ≥0 → ℝ → ℝ} (hp : MarkedPredictable F (driver R)) (a : Index) :
    Adapted F (fun t => amplitudeClock a R 0 t) := by
  intro r
  have he : amplitudeClock a R 0 r =
      fun ω => (BridgeScale.C a)⁻¹ * spent a (driver R) ω r :=
    funext fun ω => (recover_clock a hp r ω).symm
  change Measurable[F r] (amplitudeClock a R 0 r)
  rw [he]
  exact measurable_const.mul (spent_adapted hp a r)

omit m in
theorem clock_sum (a : Index) (R : Ω → ℝ≥0 → ℝ → ℝ) (hst : s ≤ t) (ω : Ω) :
    amplitudeClock a R 0 t ω = amplitudeClock a R 0 s ω + amplitudeClock a R s t ω := by
  have hh : Disjoint (Ioc 0 s) (Ioc s t) := disjoint_left.mpr fun _ h k => k.1.not_ge h.2
  unfold amplitudeClock
  rw [← Ioc_union_Ioc_eq_Ioc (show 0 ≤ s from bot_le) hst,lintegral_union measurableSet_Ioc hh]

end Unified.Local16
