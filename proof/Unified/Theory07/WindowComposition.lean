import Unified.Theory07.PathTransfer

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {Q : Measure PathR} [IsProbabilityMeasure Q]

variable {u K q x : ℝ} {J i n : ℕ}

/-- Expanded value of Theory10.Window.trans at the interval (-b.r,b.r)
and the lag (b.d,x). The parameter on each compact window runs from 0 to 1. -/
def windowRow (Q : Measure PathR) (b : Leg) (x : ℝ) : Measure ℝ :=
  (Q.restrict {w | ∀ t : Icc (0 : ℝ≥0) 1,
    x + w (t.val * (b.d : ℝ).toNNReal) ∈ Ioo (-b.r) b.r}).map
    (fun w => x + w (b.d : ℝ).toNNReal)

theorem parametrization (d : ℝ≥0) :
    Set.range (fun t : Icc (0 : ℝ≥0) 1 => t.val * d) = Iic d := by
  ext s
  constructor
  · rintro ⟨t,rfl⟩
    exact mul_le_of_le_one_left (by positivity) t.property.2
  · intro hs
    change s ≤ d at hs
    by_cases hd : d = 0
    · subst d
      exact ⟨⟨0,by simp⟩,by simp [nonpos_iff_eq_zero.mp hs]⟩
    exact ⟨⟨s/d,bot_le,(div_le_one (pos_of_ne_zero hd)).mpr hs⟩,div_mul_cancel₀ s hd⟩

theorem windowRow_eq (Q : Measure PathR) : windowRow Q = row Q := by
  funext b x
  unfold windowRow row
  rw [Real.toNNReal_coe]
  have he : {w : PathR | ∀ t : Icc (0 : ℝ≥0) 1, x + w (t.val * b.d) ∈ Ioo (-b.r) b.r} =
      {w | alive b x w} := by
    ext w
    change (∀ t : Icc (0 : ℝ≥0) 1, x + w (t.val * b.d) ∈ Ioo (-b.r) b.r) ↔
      ∀ t ∈ Iic b.d, |x + w t| < b.r
    rw [← parametrization b.d]
    simp [abs_lt]
  rw [he]

omit [IsProbabilityMeasure P] in
theorem window_survival (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (J : ℕ) (u K q : ℝ) :
    survival W P J u K q = iterateOne (windowRow Q) (plan J u K q J) := by
  rw [windowRow_eq]
  exact survival_compose h g J u K q

omit [IsProbabilityMeasure P] in
theorem window_frozen (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (J : ℕ) (u K q x : ℝ) :
    P.real (halfFailure (fun _ => x) W J u K q)ᶜ =
      iterateOne (windowRow Q) (plan J u K q J) x := by
  rw [windowRow_eq]
  exact frozen_compose h g J u K q x

omit [IsProbabilityMeasure P] in
theorem window_integral (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (J : ℕ) (u K q : ℝ) :
    Integrable (iterateOne (windowRow Q) (plan J u K q J)) ν ∧
    (∫ x, survival W P J u K q x ∂ν) =
      ∫ x, iterateOne (windowRow Q) (plan J u K q J) x ∂ν := by
  rw [window_survival h g,windowRow_eq]
  refine ⟨?_,rfl⟩
  refine (integrable_const (1 : ℝ)).mono' (iterate_meas g _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    have hm := iterate_mem g (plan J u K q J) x
    simpa only [Real.norm_eq_abs,abs_of_nonneg hm.1] using hm.2

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {μ : Measure Ξ}
  {ℱ : Filtration Clock mΞ} {M B : Clock → Ξ → ℝ} {A : Set Ξ} {law₀ : Ξ → Measure ℝ}

omit [IsProbabilityMeasure P] in
theorem startMean_iff_windows (h : IsBrownianReal W P) (g : IsBrownianReal coord Q)
    (J : ℕ) (u : Clock) (K q C : ℝ) :
    StartMean μ ℱ M B A law₀ W P J u K q C ↔
    ∀ᵐ z ∂μ, (z ∉ A → M startTime z = 0) ∧ (z ∈ A →
      0 ≤ M startTime z ∧ IsProbabilityMeasure (law₀ z) ∧ Integrable (fun x => x^4) (law₀ z) ∧
      (∫ x, x^4 ∂law₀ z) ≤ C*s J ^ 2 ∧
      μ[B u | ℱ startTime] z = M startTime z *
        ∫ x, iterateOne (windowRow Q) (plan J u K q J) x ∂law₀ z) := by
  unfold StartMean
  rw [window_survival h g]

#print axioms parametrization
#print axioms windowRow_eq
#print axioms window_survival
#print axioms window_frozen
#print axioms window_integral
#print axioms startMean_iff_windows
end Unified.Theory07.Killing
