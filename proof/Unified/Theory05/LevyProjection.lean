import Unified.Theory05.LevyPath

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ}

def project (M : Fin d → ℝ≥0 → Ω → ℝ) (c : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∑ i, c i * M i t ω

def quad (C : Fin d → Fin d → ℝ≥0 → ℝ) (c : Fin d → ℝ) (t : ℝ≥0) :=
  ∑ i, ∑ j, c i * c j * C i j t

variable {M : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → ℝ}

/-- The deterministic bracket enters the positive real part of the exponential. -/
def Joint (M : Fin d → ℝ≥0 → Ω → ℝ) (C : Fin d → Fin d → ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ c, Martingale (fourier (project M c) (quad C c)) F P

theorem joint_of_local (had : ∀ i, Adapted F (M i)) (hq : ∀ c, Monotone (quad C c))
    (hl : ∀ c, Locally (fun Y => Martingale Y F P) F (fourier (project M c) (quad C c)) P) :
    Joint M C F P := by
  intro c
  apply fourier_true _ (hq c) (hl c)
  intro t
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (had i t))

def increment (M : Fin d → ℝ≥0 → Ω → ℝ) (c : Fin d → ℝ) (s t : ℝ≥0) (ω : Ω) :=
  ∑ i, c i * (M i t ω - M i s ω)

def variance (C : Fin d → Fin d → ℝ≥0 → ℝ) (c : Fin d → ℝ) (s t : ℝ≥0) :=
  ∑ i, ∑ j, c i * c j * (C i j t - C i j s)

omit m in
theorem project_diff (M : Fin d → ℝ≥0 → Ω → ℝ) (c : Fin d → ℝ) (s t : ℝ≥0) (ω : Ω) :
    project M c t ω - project M c s ω = increment M c s t ω := by
  simp only [project,increment,mul_sub,Finset.sum_sub_distrib]

theorem quad_diff (C : Fin d → Fin d → ℝ≥0 → ℝ) (c : Fin d → ℝ) (s t : ℝ≥0) :
    quad C c t - quad C c s = variance C c s t := by
  simp only [quad,variance,mul_sub,Finset.sum_sub_distrib]

theorem joint_event (h : Joint M C F P) (c : Fin d → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ ω in A, phase (increment M c s t ω) ∂P) = (P.real A : ℂ) * normal (variance C c s t) := by
  simpa only [project_diff, quad_diff] using event_step (h c) hst ha

def pathSum (M : Fin d → ℝ≥0 → Ω → ℝ) (c : ℕ → Fin d → ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, increment M (c k) (t k) (t (k+1)) ω

def pathVar (C : Fin d → Fin d → ℝ≥0 → ℝ) (c : ℕ → Fin d → ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) :=
  ∑ k ∈ Finset.range n, variance C (c k) (t k) (t (k+1))

variable {t : ℕ → ℝ≥0}

theorem joint_path_event (h : Joint M C F P) (c : ℕ → Fin d → ℝ) (ht : Monotone t)
    (n : ℕ) {A : Set Ω} (ha : MeasurableSet[F (t 0)] A) :
    (∫ ω in A, phase (pathSum M c t n ω) ∂P) = (P.real A : ℂ) * normal (pathVar C c t n) := by
  simpa only [pathPhase,project_diff,quad_diff,pathSum,pathVar] using
    path_event ht n (fun k _ => h (c k)) ha

theorem joint_path (h : Joint M C F P) (c : ℕ → Fin d → ℝ) (ht : Monotone t) (n : ℕ) :
    P[fun ω => phase (pathSum M c t n ω) | F (t 0)] =ᵐ[P]
      fun _ => normal (pathVar C c t n) := by
  have he : (fun ω => phase (pathSum M c t n ω)) =
      pathPhase (fun k => project M (c k)) t n := by
    funext ω
    simp only [pathPhase,project_diff,pathSum]
  rw [he]
  have hp := path_cond ht n (fun k _ => h (c k))
  simp only [quad_diff] at hp
  exact hp

#print axioms joint_path
end Theory05.Levy
