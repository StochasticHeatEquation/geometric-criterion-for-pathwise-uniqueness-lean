import Unified.Local16.LogActual

/-! The predictable compensation of actual squared jumps holds with
no cutoff. The unweighted sum has finite expectation on the whole horizon. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def jumpSquares (D : MarkedPRM a P F) (L : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 × Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ p in before T, ENNReal.ofReal (W (p.1,ω)) *
    ENNReal.ofReal ((L p.1 ω - Function.leftLim (fun r => L r ω) p.1)^2) ∂D.N ω

theorem log_variation [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    (∀ W : ℝ≥0 × Ω → ℝ, Measurable[F.predictable] W →
      AEMeasurable (jumpSquares D L W T) Q ∧
      (∫⁻ ω, jumpSquares D L W T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q) ∧
    (∫⁻ ω, jumpSquares D L (fun _ => 1) T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, amplitudeClock a R 0 T ω ∂Q ∧
    (∫⁻ ω, jumpSquares D L (fun _ => 1) T ω ∂Q) < ∞ := by
  intro R Z Q L
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have h (W : ℝ≥0 × Ω → ℝ) (hw : Measurable[F.predictable] W) :
      AEMeasurable (jumpSquares D L W T) Q ∧
      (∫⁻ ω, jumpSquares D L W T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, testedClock a R W T ω ∂Q := by
    have hj : jumpSquares D L W T =ᵐ[Q] testedJumps D Z W T := by
      filter_upwards [log_actual ha hA hξ hγ hx hy ho hd he T,
        hz.filter_mono hac.ae_le] with ω hs h₀
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (before_meas T),
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₀)] with p ht h₂
      exact congrArg (fun x : ℝ => ENNReal.ofReal (W (p.1,ω)) * ENNReal.ofReal (x^2))
        (hs.2.1 p.1 (pos_of_ne_zero h₂) ht)
    have hh := log_square_compensation ha hA hξ hγ hx hy ho hd he hw T
    exact ⟨hh.1.congr hj.symm,(lintegral_congr_ae hj).trans hh.2⟩
  have heq := (h (fun _ => 1) measurable_const).2
  have hid (ω) : testedClock a R (fun _ => 1) T ω = amplitudeClock a R 0 T ω := by
    simp [testedClock,amplitudeClock]
  simp_rw [hid] at heq
  refine ⟨h,heq,heq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
  simpa only [Measure.restrict_univ] using (entropy_balance ha hA hξ hγ hx hy ho hd he
    (show 0 ≤ T from bot_le) le_rfl MeasurableSet.univ).2

end Unified.Local16
