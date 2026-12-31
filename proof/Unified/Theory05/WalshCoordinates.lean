import Unified.Theory05.WalshMask

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable {M : Fin d → ℝ≥0 → Ω → ℝ} {B : Fin d → NoiseSet}

/-- A coordinate formulation to be supplied under the law of interest.
In particular, no change-of-measure property is inferred here. -/
def Coordinates (M : Fin d → ℝ≥0 → Ω → ℝ) (B : Fin d → NoiseSet)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, (∀ i, Martingale (stoppedProcess (M i) (τ n)) F P) ∧
      ∀ i j, Martingale (stoppedProcess
        (fun t ω => M i t ω * M j t ω - clock B i j t) (τ n)) F P

theorem sum_mg {ι : Type*} (S : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i, Martingale (X i) F P) : Martingale (∑ i ∈ S, X i) F P := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (martingale_zero F P (E := ℝ))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Coordinates.projected (h : Coordinates M B F P) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
      ∀ n c, Martingale (stoppedProcess (project M c) (τ n)) F P ∧
        Martingale (stoppedProcess
          (fun t ω => project M c t ω ^ 2 - quad (clock B) c t) (τ n)) F P := by
  obtain ⟨τ,hs,hτ⟩ := h
  refine ⟨τ,hs,fun n c => ⟨?_,?_⟩⟩
  · have he : stoppedProcess (project M c) (τ n) =
        ∑ i, c i • stoppedProcess (M i) (τ n) := by
      funext t ω
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stoppedProcess,project]
    rw [he]
    exact sum_mg _ fun i => ((hτ n).1 i).smul (c i)
  · have he : stoppedProcess (fun t ω => project M c t ω ^ 2 - quad (clock B) c t) (τ n) =
        ∑ i, ∑ j, (c i * c j) • stoppedProcess
          (fun t ω => M i t ω * M j t ω - clock B i j t) (τ n) := by
      funext t ω
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stoppedProcess,project,quad,
        sq,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [he]
    exact sum_mg _ fun i => sum_mg _ fun j => ((hτ n).2 i j).smul (c i*c j)

theorem Coordinates.local_pair (h : Coordinates M B F P) (hz : ∀ i, M i 0 = 0)
    (c : Fin d → ℝ) :
    Locally (fun Z => Martingale Z F P) F (project M c) P ∧
    Locally (fun Z => Martingale Z F P) F
      (fun t ω => project M c t ω ^ 2 - quad (clock B) c t) P := by
  obtain ⟨τ,hs,hm⟩ := h.projected
  refine ⟨local_zero hs ?_ (fun n => (hm n c).1),local_zero hs ?_ (fun n => (hm n c).2)⟩
  · funext ω
    simp [project,hz]
  · funext ω
    simp [project,hz,quad,clock_zero]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  (W : WhiteNoise P F)

theorem mask_coordinates (law : Scalar W) (B : Fin d → NoiseSet) :
    Coordinates (observations W B) B F P := by
  obtain ⟨τ,hs,hm⟩ := all_stopped law (fun i => mask_pred F (B i)) (fun i => mask_local F P (B i))
  let e (i : Fin d) := fun j => if j = i then (1:ℝ) else 0
  have he (i : Fin d) : project (observations W B) (e i) = observations W B i := by
    funext t ω
    simp [project,e]
  refine ⟨τ,hs,fun n => ⟨?_,?_⟩⟩
  · intro i
    rw [← he i]
    exact (hm n).2.1 (e i)
  · intro i j
    have hc : centered (observations W B) (fun k => mask (B k)) (e i) (e j) =
        fun t ω => observations W B i t ω * observations W B j t ω - clock B i j t := by
      funext t ω
      rw [centered,he,he]
      simp [gramPath,e,cov_mask]
    rw [← hc]
    exact (hm n).2.2 (e i) (e j)

#print axioms mask_coordinates
end Theory05.Walsh
