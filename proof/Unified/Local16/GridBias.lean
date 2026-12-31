import Unified.Local16.LogActual

/-! Move the terminal density to an arbitrary countable grid, including
grid points beyond the horizon. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {τ : Ω → ℝ≥0}

theorem grid_bias (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hτ : (range τ).Countable) (he : ∀ t, MeasurableSet[F t] {ω | τ ω = t})
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (T : ℝ≥0) :
    let W := fun ω => Z (min (τ ω) T) ω
    Measurable (fun ω => g (W ω)) ∧
    (∫⁻ ω, g (W ω) ∂Bias.law P Z T) = ∫⁻ ω, ENNReal.ofReal (W ω) * g (W ω) ∂P := by
  intro W
  have hu (t) : MeasurableSet[F t] (univ ∩ {ω | τ ω = t}) := by
    rw [univ_inter]
    exact he t
  let Y := fun t ω => g (Z (min t T) ω)
  have hY (t) : Measurable (Y t) := hg.comp ((hm.1 _).measurable.mono (F.le _) le_rfl)
  refine ⟨by simpa only [indicator_univ] using partition_meas hτ MeasurableSet.univ hu hY,?_⟩
  have h := partition_integral (P := Bias.law P Z T) hτ hu Y
  have k := partition_integral (P := P) hτ hu
    (fun t ω => ENNReal.ofReal (Z (min t T) ω) * Y t ω)
  rw [Measure.restrict_univ] at h k
  refine h.trans (Eq.trans (tsum_congr fun t => ?_) k.symm)
  let B := univ ∩ {ω | τ ω = t.val}
  have hB : MeasurableSet B := F.le _ _ (hu _)
  change (∫⁻ ω in B, Y t ω ∂Bias.law P Z T) =
    ∫⁻ ω in B, ENNReal.ofReal (Z (min t T) ω) * Y t ω ∂P
  rcases le_total t.val T with ht|ht
  · have hy : Measurable[F t.val] (Y t.val) := by
      unfold Y
      rw [min_eq_left ht]
      exact hg.comp (hm.1 _).measurable
    rw [← lintegral_indicator hB, Bias.project hm hn ht (hy.indicator (hu t.val)),
      ← lintegral_indicator hB,min_eq_left ht]
    refine lintegral_congr fun ω => ?_
    by_cases hω : τ ω = t.val <;> simp [B,hω]
  · rw [← lintegral_indicator hB,Bias.law,lintegral_withDensity_eq_lintegral_mul _
      ((hm.1 _).measurable.mono (F.le _) le_rfl).ennreal_ofReal ((hY _).indicator hB),
      ← lintegral_indicator hB,min_eq_right ht]
    refine lintegral_congr fun ω => ?_
    by_cases hω : τ ω = t.val <;> simp [B,hω]

end Unified.Local16
