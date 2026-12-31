import Unified.Local18.SourceGrid

/-!
Unit hit with the recovered terminal density. All solution-specific
estimates below are only needed for nonzero initial measures. The
descent reading may differ from the continuous density on a null set
of spatial points. The bounds are for one terminal time.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

attribute [local instance] measurable_state_eq

variable {Q : Kernel FM FM} [IsMarkovKernel Q] {γ c D q β A R : ℝ} {L : ℝ≥0∞}

def positiveOrder (Q : Kernel FM FM) : Prop :=
  ∀ μ ν : FM, μ ≠ 0 → ν ≠ 0 → ∃ P : Measure (FM × FM), IsProbabilityMeasure P ∧
    P.map Prod.fst = Q (μ + ν) ∧ P.map Prod.snd = Q μ ∧
    ∀ᵐ z ∂P, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)

def positiveSurvival (Q : Kernel FM FM) (A R : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → ∀ a b : ℝ, b - a = 1 →
    (Q μ).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
      A * ∫ y, (∫ x in Ioo (a - 4 * R) (b + 4 * R), heatKernel 1 (y - x)) ∂(μ : Measure ℝ)

def descentAt (P : Measure FM) (μ : FM) (γ c D : ℝ) : Prop :=
  ∀ᵐ x ∂spatial,
    P.real {η | (readProfile η x : ℝ) < HeatStart.evolve μ 1 x / 2} ≤
      D * Real.exp (-c * HeatStart.evolve μ 1 x ^ (1 - γ))

omit [IsMarkovKernel Q] in
theorem descent_from_reading {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : FM} {X : Ω → FM} {G : Ω → ℝ → ℝ≥0}
    (mx : Measurable X) (law : P.map X = Q μ)
    (reg : ∀ᵐ η ∂Q μ, η ∈ regularMeasures)
    (mg : Measurable (Function.uncurry G))
    (gr : ∀ᵐ w ∂P, (X w : Measure ℝ) = Paths.densityMeasure (G w))
    (bridge : ∀ x, P.real {w | (G w x : ℝ) ≤ HeatStart.evolve μ 1 x / 2} ≤
      D * Real.exp (-c * HeatStart.evolve μ 1 x ^ (1 - γ))) :
    descentAt (Q μ) μ γ c D := by
  rw [← law] at reg ⊢
  exact ae_restrict_of_ae (transfer_descent (v := readProfile) (W := HeatStart.evolve μ 1)
    (F := fun x => D * Real.exp (-c * HeatStart.evolve μ 1 x ^ (1 - γ)))
    mx profile_joint mg (reg.mono fun η h => ⟨(recoveredProfile η).continuous, recover_spec h⟩)
    gr bridge)

structure PositiveInputs (Q : Kernel FM FM) (γ c D q β : ℝ) (L : ℝ≥0∞) : Prop where
  regular : ∀ μ, μ ≠ 0 → ∀ᵐ η ∂Q μ, η ∈ regularMeasures
  order : positiveOrder Q
  moments : ∀ μ, μ ≠ 0 → edgeMoments (Q μ) (massScale μ) q β L
  descent : ∀ μ, μ ≠ 0 → descentAt (Q μ) μ γ c D

theorem from_positive (zero : Q 0 = Measure.dirac 0) (me : MeasurableSet unitEvent)
    (h : PositiveInputs Q γ c D q β L) (hq : 1 ≤ q) (hb : 1 < β)
    (hl : L < ∞) (hd : 0 ≤ D) :
    ∃ ζ B : ℝ, 0 < ζ ∧ 0 ≤ B ∧ UnitInputs Q unitEvent readProfile γ ζ c B D := by
  obtain ⟨ζ, B, hz, hp, coeff⟩ := holder_from_source hq hb hl
  refine ⟨ζ, B, hz, hp, me, profile_joint, ?_, terminalOrder_of_nonzero zero h.order, ?_, ?_⟩
  · intro μ
    by_cases hm : μ = 0
    · subst μ
      rw [zero, ae_dirac_eq]
      exact reads_recovered regular_zero
    exact (h.regular μ hm).mono fun _ hr => reads_recovered hr
  · intro μ
    by_cases hm : μ = 0
    · subst μ
      refine ⟨fun _ => 0, integrable_const _, ?_, ?_⟩
      · rw [integral_zero]
        exact mul_nonneg hp (scale_pos _).le
      rw [zero, ae_dirac_eq]
      change modulusBound ζ 0 (fun x => (readProfile 0 x : ℝ))
      simp [modulusBound, profile_zero]
    exact coeff (Q μ) _ (scale_pos μ) (h.moments μ hm)
  intro μ
  by_cases hm : μ = 0
  · subst μ
    apply ae_of_all
    intro x
    have e : {η : FM | (readProfile η x : ℝ) < HeatStart.evolve 0 1 x / 2} = ∅ := by
      ext η
      simp [HeatStart.evolve]
    rw [e, measureReal_empty]
    exact mul_nonneg hd (Real.exp_pos _).le
  exact h.descent μ hm

omit [IsMarkovKernel Q] in
theorem unitEvent_integral_zero (zero : Q 0 = Measure.dirac 0) :
    (∫ η, unitEvent.indicator (fun _ => (1 : ℝ)) η ∂Q 0) = 0 := by
  rw [zero, integral_dirac, indicator_of_notMem no_hit_zero]

theorem recovered_unit_upper (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    (i : Integrable (fun η => HeatStart.evolve η 1 0) (K 1 0))
    (mean : (∫ η, HeatStart.evolve η 1 0 ∂K 1 0) = HeatStart.evolve 0 2 0)
    (me : MeasurableSet unitEvent) (h : PositiveInputs (K 1) γ c D q β L)
    (surv : positiveSurvival (K 1) A R)
    (hq : 1 ≤ q) (hb : 1 < β) (hl : L < ∞)
    (ha : 0 ≤ A) (hr : 0 < R) (hg : γ < 1) (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  have zero := zero_law_from_mean i mean
  obtain ⟨ζ, B, hz, hp, h'⟩ := from_positive zero me h hq hb hl hd
  exact unitHit_upper_of_intervals K h' (survival_of_nonzero zero surv) ha hr hg hz hc hp hd

end Unified.Local18
