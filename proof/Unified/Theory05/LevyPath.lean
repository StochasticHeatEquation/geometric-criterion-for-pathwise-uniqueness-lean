import Unified.Theory05.LevyLocal

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

/-- The next increment may have a different scalar projection. -/
theorem append_step {X : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ}
    (h : Martingale (fourier X q) F P) {s t : ℝ≥0} (hst : s ≤ t)
    {Y : Ω → ℂ} (hy : StronglyMeasurable[F s] Y) (hn : ∀ ω, ‖Y ω‖ = 1)
    {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ ω in A, Y ω * step X s t ω ∂P) =
      (∫ ω in A, Y ω ∂P) * normal (q t - q s) := by
  have hi : Integrable (fun ω => Y ω * step X s t ω) P :=
    (step_int h hst).bdd_mul (hy.mono (F.le s)).aestronglyMeasurable
      (ae_of_all _ fun ω => (hn ω).le)
  have he : P[fun ω => Y ω * step X s t ω | F s] =ᵐ[P]
      fun ω => Y ω * normal (q t - q s) :=
    (cond_mul hy hi (step_int h hst)).trans
      (EventuallyEq.rfl.mul (conditional_step h hst))
  rw [← setIntegral_condExp (F.le s) hi ha]
  exact (integral_congr_ae (ae_restrict_of_ae he)).trans (integral_mul_const _ _)

def pathPhase (X : ℕ → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :=
  phase (∑ k ∈ Finset.range n, (X k (t (k+1)) ω - X k (t k) ω))

omit m in
theorem path_succ (X : ℕ → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    pathPhase X t (n+1) = fun ω => pathPhase X t n ω * step (X n) (t n) (t (n+1)) ω := by
  funext ω
  rw [pathPhase,Finset.sum_range_succ,phase_add]
  rfl

variable {X : ℕ → ℝ≥0 → Ω → ℝ} {q : ℕ → ℝ≥0 → ℝ} {t : ℕ → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem path_meas (ht : Monotone t) (n : ℕ)
    (hm : ∀ k < n, Martingale (fourier (X k) (q k)) F P) :
    StronglyMeasurable[F (t n)] (pathPhase X t n) := by
  induction n with
  | zero =>
    unfold pathPhase
    simp only [Finset.range_zero, Finset.sum_empty]
    exact stronglyMeasurable_const
  | succ n ih =>
    rw [path_succ]
    have hs := ht (Nat.le_succ n)
    exact ((ih (fun k hk => hm k (by omega))).mono (F.mono hs)).mul
      (step_meas (hm n (by omega)) hs)

theorem path_int (ht : Monotone t) (n : ℕ)
    (hm : ∀ k < n, Martingale (fourier (X k) (q k)) F P) :
    Integrable (pathPhase X t n) P :=
  (integrable_const (1:ℝ)).mono' ((path_meas ht n hm).mono (F.le _)).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase _).le)

/-- Event version of the joint conditional characteristic function. No
interval or variance is required to have positive length. -/
theorem path_event (ht : Monotone t) (n : ℕ)
    (hm : ∀ k < n, Martingale (fourier (X k) (q k)) F P)
    {A : Set Ω} (ha : MeasurableSet[F (t 0)] A) :
    (∫ ω in A, pathPhase X t n ω ∂P) =
      (P.real A : ℂ) * normal (∑ k ∈ Finset.range n, (q k (t (k+1)) - q k (t k))) := by
  induction n with
  | zero => simp [pathPhase,normal,phase,Complex.real_smul]
  | succ n ih =>
    have hh := fun k (hk : k < n) => hm k (by omega)
    rw [path_succ,append_step (hm n (by omega)) (ht (Nat.le_succ n)) (path_meas ht n hh)
      (fun _ => norm_phase _) (F.mono (ht (Nat.zero_le n)) A ha),
      ih hh,Finset.sum_range_succ,normal_add,mul_assoc]

theorem path_cond (ht : Monotone t) (n : ℕ)
    (hm : ∀ k < n, Martingale (fourier (X k) (q k)) F P) :
    P[pathPhase X t n | F (t 0)] =ᵐ[P]
      fun _ => normal (∑ k ∈ Finset.range n, (q k (t (k+1)) - q k (t k))) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (path_int ht n hm)
    (fun _ _ _ => (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro A ha _
  rw [path_event ht n hm ha,setIntegral_const,Complex.real_smul]

#print axioms path_event
#print axioms path_cond
end Theory05.Levy
