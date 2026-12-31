import Unified.Theory05.WalshStopped

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable {H : Fin d → Field Ω} {M : Fin d → ℝ≥0 → Ω → ℝ}

/-- Match Mathlib's convention at stops equal to the initial time. -/
theorem local_zero {X : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hs : IsLocalizingSequence F τ P) (hz : X 0 = 0)
    (hm : ∀ n, Martingale (stoppedProcess X (τ n)) F P) :
    Locally (fun Y => Martingale Y F P) F X P := by
  refine ⟨τ,hs,fun n => ?_⟩
  have he : stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) =
      stoppedProcess X (τ n) := by
    funext t ω
    rw [stoppedProcess_indicator_comm]
    by_cases h : ⊥ < τ n ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      unfold stoppedProcess
      rw [le_bot_iff.mp (le_of_not_gt h),min_eq_right bot_le]
      exact (congrFun hz ω).symm
  rw [he]
  exact hm n

theorem polar {τ : Ω → WithTop ℝ≥0}
    (hm : ∀ c, Martingale (stoppedProcess (centered M H c c) τ) F P)
    (c b : Fin d → ℝ) :
    Martingale (stoppedProcess (centered M H c b) τ) F P := by
  have he : stoppedProcess (centered M H c b) τ =
      (1/2 : ℝ) • (stoppedProcess (centered M H (c+b) (c+b)) τ -
        stoppedProcess (centered M H c c) τ - stoppedProcess (centered M H b b) τ) := by
    funext t ω
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,stoppedProcess,centered,gram_polar,
      project,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  rw [he]
  exact (((hm (c+b)).sub (hm c)).sub (hm b)).smul _

def CommonLaw (M : Fin d → ℝ≥0 → Ω → ℝ) (H : Fin d → Field Ω)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, (∀ i, Global P (stopField (τ n) (H i))) ∧
      (∀ c, Martingale (stoppedProcess (project M c) (τ n)) F P) ∧
      ∀ c b, Martingale (stoppedProcess (centered M H c b) (τ n)) F P

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  (law : Scalar W) (hp : ∀ i, PredictableField F (H i)) (hl : ∀ i, LocallySquareIntegrable P (H i))

include law in
theorem all_stopped : CommonLaw (sample W hp hl) H F P := by
  obtain ⟨τ,hs,hg⟩ := common hp hl
  refine ⟨τ,hs,fun n => ⟨hg n,?_,?_⟩⟩
  · exact fun c => (stopped_square law hp hl c (hs.isStoppingTime n) (hg n)).1
  · exact polar fun c => (stopped_square law hp hl c (hs.isStoppingTime n) (hg n)).2

include law in
theorem cross_local (c b : Fin d → ℝ) :
    Locally (fun Y => Martingale Y F P) F (centered (sample W hp hl) H c b) P := by
  obtain ⟨τ,hs,hm⟩ := all_stopped law hp hl
  apply local_zero hs _ (fun n => (hm n).2.2 c b)
  funext ω
  have eq (i j : Fin d) : cov (H i) (H j) 0 ω = 0 := by simp [cov,slab]
  simp [centered,project,sample,(localIntegral_spec W (hp _) (hl _)).2.1,gramPath,eq]

include law in
theorem square_local (c : Fin d → ℝ) :
    Locally (fun Y => Martingale Y F P) F
      (fun t ω => (∑ i, c i * localIntegral W (hp i) (hl i) t ω)^2 -
        ∑ i, ∑ j, c i * c j * cov (H i) (H j) t ω) P := by
  simp only [sq]
  exact cross_local law hp hl c c

#print axioms all_stopped
#print axioms square_local
end Theory05.Walsh
