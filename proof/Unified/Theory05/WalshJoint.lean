import Unified.Theory05.WalshBrownian

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)


/-- Joint compensation under the original law, including the driving
integral of the density, with a single sequence of stopping times. -/
def Joint (B : Fin d → NoiseSet) (K : Field Ω) (X : ℝ≥0 → Ω → ℝ) :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧ ∀ n,
    Martingale (stoppedProcess X (τ n)) F P ∧
    Martingale (stoppedProcess (fun t ω => X t ω ^ 2 - energy K t ω) (τ n)) F P ∧
    (∀ i, Martingale (stoppedProcess (observations W B i) (τ n)) F P) ∧
    (∀ i, Martingale (stoppedProcess (fun t ω =>
      observations W B i t ω * X t ω - cov (mask (B i)) K t ω) (τ n)) F P) ∧
    ∀ i j, Martingale (stoppedProcess (fun t ω =>
      observations W B i t ω * observations W B j t ω - clock B i j t) (τ n)) F P

theorem joint_of_scalar (sc : Scalar W) (B : Fin d → NoiseSet) :
    Joint W B K (localIntegral W p l) := by
  let H : Fin (d+1) → Field Ω := Fin.cases K (fun i => mask (B i))
  have hp : ∀ i, PredictableField F (H i) :=
    Fin.cases (by simpa [H] using p) (fun i => by simpa [H] using mask_pred F (B i))
  have hl : ∀ i, LocallySquareIntegrable P (H i) :=
    Fin.cases (by simpa [H] using l) (fun i => by simpa [H] using mask_local F P (B i))
  let M := sample W hp hl
  let e (i : Fin (d+1)) := fun j => if j = i then (1:ℝ) else 0
  have he (i) : project M (e i) = M i := by
    funext t ω
    simp [project,e]
  have hx (i j) : centered M H (e i) (e j) = fun t ω =>
      M i t ω * M j t ω - cov (H i) (H j) t ω := by
    funext t ω
    rw [centered,he,he]
    simp [gramPath,e]
  obtain ⟨τ,hτ,hm⟩ := all_stopped sc hp hl
  refine ⟨τ,hτ,fun n => ?_⟩
  have ha (i) : Martingale (stoppedProcess (M i) (τ n)) F P := by
    rw [← he i]
    exact (hm n).2.1 (e i)
  have hc (i j) : Martingale (stoppedProcess (fun t ω =>
      M i t ω * M j t ω - cov (H i) (H j) t ω) (τ n)) F P := by
    rw [← hx i j]
    exact (hm n).2.2 (e i) (e j)
  refine ⟨ha 0,?_,fun i => ha i.succ,fun i => hc i.succ 0,?_⟩
  · have h : cov K K = energy K := by
      funext t ω
      rw [energy_eq p]
      simp [cov,sq]
    rw [← h]
    simp only [sq]
    exact hc 0 0
  · intro i j
    have h := hc i.succ j.succ
    change Martingale (stoppedProcess (fun t ω =>
      observations W B i t ω * observations W B j t ω -
      cov (mask (B i)) (mask (B j)) t ω) (τ n)) F P at h
    simpa only [cov_mask] using h

#print axioms joint_of_scalar
end Theory05.Walsh
