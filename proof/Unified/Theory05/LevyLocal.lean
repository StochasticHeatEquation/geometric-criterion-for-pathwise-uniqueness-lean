import Unified.Theory05.LevyStep
import Mathlib.Probability.Process.LocalProperty
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℂ}

/-- The stopped-process convention and eventual identity are as in
Unified.Clock.gap_estimate. A complex process requires domination on both
sides, so we pass to the limit on each event instead of applying Fatou. -/
theorem bounded_local (had : StronglyAdapted F Z)
    (hl : Locally (fun Y => Martingale Y F P) F Z P)
    (hb : ∀ T, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ T, ∀ ω, ‖Z t ω‖ ≤ B) :
    Martingale Z F P := by
  obtain ⟨τ,hτ,hm⟩ := hl
  let Y (n : ℕ) := stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (Z i)) (τ n)
  have hi (t : ℝ≥0) : Integrable (Z t) P := by
    obtain ⟨B,_,hB⟩ := hb t
    exact (integrable_const B).mono' ((had t).mono (F.le t)).aestronglyMeasurable
      (ae_of_all _ (hB t le_rfl))
  have lim (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun n => ∫ ω in A, Y n t ω ∂P) atTop (𝓝 (∫ ω in A, Z t ω ∂P)) := by
    obtain ⟨B,h0,hB⟩ := hb t
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((hm n).integrable t).aestronglyMeasurable.restrict) (integrable_const B) ?_ ?_
    · intro n
      apply ae_of_all
      intro ω
      have hu : min (t : WithTop ℝ≥0) (τ n ω) ≠ ⊤ :=
        ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
      unfold Y stoppedProcess
      dsimp only
      by_cases h : ⊥ < τ n ω
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h)]
        exact hB _ ((WithTop.untopA_le_iff hu).mpr (min_le_left ..)) ω
      · rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h),norm_zero]
        exact h0
    · apply ae_restrict_of_ae
      filter_upwards [hτ.tendsto_top] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
      have hp : ⊥ < τ n ω := bot_le.trans_lt hn
      unfold Y
      rw [stoppedProcess_eq_of_le hn.le,indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hp)]
  refine ⟨had,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  exact tendsto_nhds_unique ((lim s A).congr' (Eventually.of_forall (fun n => (hm n).setIntegral_eq hst hA)))
    (lim t A)

omit m in
theorem norm_fourier (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖fourier X q t ω‖ = Real.exp (q t / 2) := by
  simp [fourier,Complex.norm_exp]

theorem fourier_true {X : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ} (had : Adapted F X)
    (hq : Monotone q) (hl : Locally (fun Y => Martingale Y F P) F (fourier X q) P) :
    Martingale (fourier X q) F P := by
  apply bounded_local _ hl
  · intro T
    refine ⟨Real.exp (q T / 2),(Real.exp_pos _).le,fun t ht ω => ?_⟩
    rw [norm_fourier]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hq ht) (by norm_num))
  · intro t
    have hm : Measurable[F t] (fun ω => (X t ω : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (had t)
    exact (Complex.continuous_exp.measurable.comp
      ((hm.mul measurable_const).add measurable_const)).stronglyMeasurable

#print axioms fourier_true
end Theory05.Levy
