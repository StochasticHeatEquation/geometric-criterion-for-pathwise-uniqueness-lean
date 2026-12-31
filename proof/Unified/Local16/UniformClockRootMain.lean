import Unified.Local16.UniformClockRootBefore

/- v8 regularized-stopped-moments-proof. The number constant T a γ M
   is defined without a path, integrator, stopping level, shift or interval.
   Conv.integrand uses exponent 1 on the already evaluated amplitude v. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Unified.Conv
namespace Unified.Local16
open RootAux ClockRoot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [F.IsComplete P]
    {T M : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {ι : Type*} {b : HilbertBasis ι ℝ Conv.Space} {J : ℝ≥0 → Ω → Conv.Space}
    {d : Driver P F a}

/-- First hit of each *real* level, capped at T. The certificate includes the
    stopped stochastic integral with the original driver, its pre-stop
    identification and both intermediate bounds at the actual initial mass. -/
theorem uniform_stopped_clock_root (_hT : 0 < T) (h : Admissible a γ)
    (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞)) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (hg : Growth T P a γ u v)
    (hf : ∀ᵐ ω ∂P, accrued a v ω T ≠ ∞) (hl : MassBudget P T μ u)
    (j : d.Integral b T (Conv.integrand T 1 v) J)
    (hr : ∀ᵐ ω ∂P, Conv.Represents T μ u J ω) :
    constant T a γ M ≠ ∞ ∧ ∀ m : ℝ, 0 < m → ∃ N,
      Stopped d T γ M μ u v (ENNReal.ofReal m) N ∧
      (∫⁻ ω, ‖U T μ N ω‖ₑ ∂P) +
        (∫⁻ ω, B T a v (ENNReal.ofReal m) ω ^ (1/a:ℝ) ∂P) ≤ constant T a γ M := by
  refine ⟨constant_fin h T M,fun m _ => ?_⟩
  obtain ⟨N,k⟩ := construct h (ENNReal.ofReal_ne_top (r:=m)) hM hu hv hg hf hl j hr
  exact ⟨N,k,k.estimates.total⟩

/-- Fatou on the **sum** preserves the same bound. On a path with finite
    original clock, every sufficiently large integer level gives hit = T. -/
theorem uniform_full_clock_root (_hT : 0 < T) (h : Admissible a γ)
    (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞)) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (hg : Growth T P a γ u v)
    (hf : ∀ᵐ ω ∂P, accrued a v ω T ≠ ∞) (hl : MassBudget P T μ u)
    (j : d.Integral b T (Conv.integrand T 1 v) J)
    (hr : ∀ᵐ ω ∂P, Conv.Represents T μ u J ω) :
    constant T a γ M ≠ ∞ ∧
      (∫⁻ ω, fullNorm T u ω ∂P) + (∫⁻ ω, accrued a v ω T ^ (1/a:ℝ) ∂P) ≤
        constant T a γ M := by
  have lift (n : ℕ) := construct h (m:=(n:ℝ≥0∞)+1) (by simp) hM hu hv hg hf hl j hr
  choose N hN using lift
  exact ⟨constant_fin h T M, ClockRoot.remove hv hf (fun n => U T μ (N n))
    (fun n => (hN n).measurable) (fun n => (hN n).agreement)
    (fun n => (hN n).estimates.total) hu⟩

end Unified.Local16
