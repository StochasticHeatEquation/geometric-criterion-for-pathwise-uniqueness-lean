import DotBias6.WhiteMassChange
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}



def pairH (J H : Theory05.Walsh.Field Ω) : Fin 2 → Theory05.Walsh.Field Ω := ![J,H]
def pairB (a : ℝ) : Fin 2 → ℝ := ![1,a]

theorem pair_pred (j : PredictableField F J) (p : PredictableField F H) :
    ∀ i, PredictableField F (pairH J H i) := by
  intro i
  fin_cases i
  · exact j
  · exact p

theorem pair_local (f : LocallySquareIntegrable P J) (l : LocallySquareIntegrable P H) :
    ∀ i, LocallySquareIntegrable P (pairH J H i) := by
  intro i
  fin_cases i
  · exact f
  · exact l

theorem pair_formula (j : PredictableField F J) (p : PredictableField F H)
    {ω : Ω} (hj : pathEnergy J t ω ≠ ∞) (hh : pathEnergy H t ω ≠ ∞) (a : ℝ) :
    energy (mix (pairH J H) (pairB a)) t ω =
      energy J t ω + 2*a*cov H J t ω + a^2*energy H t ω := by
  have hf : ∀ i, pathEnergy (pairH J H i) t ω ≠ ∞ := by
    intro i
    fin_cases i
    · exact hj
    · exact hh
  have he := gram_eq (pair_pred j p) (pairB a) (pairB a) t ω hf
  have hjj : cov J J t ω = energy J t ω := by simp only [cov,energy_eq j,sq]
  have hhh : cov H H t ω = energy H t ω := by simp only [cov,energy_eq p,sq]
  have hhj : cov J H t ω = cov H J t ω := by simp only [cov,mul_comm (readAt J ω _) (readAt H ω _)]
  have hm : energy (mix (pairH J H) (pairB a)) t ω =
      cov (mix (pairH J H) (pairB a)) (mix (pairH J H) (pairB a)) t ω := by
    simp only [energy_eq (pred_mix (pair_pred j p) (pairB a)),cov,sq]
  rw [hm,he]
  simp [gramPath,Fin.sum_univ_two,pairH,pairB,hjj,hhh,hhj]
  ring

theorem pair_density (W : WhiteNoise P F) (j : PredictableField F J)
    (f : LocallySquareIntegrable P J) (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hj : ∀ t ω, pathEnergy J t ω ≠ ∞) (hh : ∀ t ω, pathEnergy H t ω ≠ ∞)
    {B : ℝ} (bj : ∀ t ω, energy J t ω ≤ B) (bh : ∀ t ω, energy H t ω ≤ B)
    (a : ℝ) (hσ : IsStoppingTime F σ) :
    let M := likelihood W (pred_mix (pair_pred j p) (pairB a))
      (local_mix (pair_pred j p) (pair_local f l) (pairB a))
    Martingale (stoppedProcess M σ) F P ∧
    ∀ᵐ ω ∂P, ∀ t, M t ω = likelihood W j f t ω *
      exp (a*(localIntegral W p l t ω - cov H J t ω) - a^2*energy H t ω/2) := by
  intro M
  let k := pred_mix (pair_pred j p) (pairB a)
  let h := local_mix (pair_pred j p) (pair_local f l) (pairB a)
  have hm : Martingale M F P := by
    apply Tilt.all_times
    intro T
    have ht := joint_of_scalar W k h (scalar W) (d := 0) Fin.elim0
    have hu := Joint.exponentials W k h ht regular Grid.real_ito T
    refine (true_density W k h T (R := 2*B + 2*a^2*B) ?_ hu).1
    intro t _ ω
    have hn : 0 ≤ energy (mix (pairH J H) (pairB (-a))) t ω := ENNReal.toReal_nonneg
    rw [pair_formula j p (hj t ω) (hh t ω)] at hn ⊢
    linarith [bj t ω,mul_le_mul_of_nonneg_left (bh t ω) (sq_nonneg a)]
  refine ⟨Grid.sample hm ?_ hσ,?_⟩
  · filter_upwards [realEnergy_regular k h] with ω he
    exact (((localIntegral_spec W k h).1.1 ω).sub (he.2.2.div_const 2)).rexp
  filter_upwards [walsh_mix_eq W (pair_pred j p) (pair_local f l) (pairB a)] with ω he t
  have he' : localIntegral W k h t ω = localIntegral W j f t ω + a*localIntegral W p l t ω := by
    refine (he t).trans ?_
    simp only [Theory05.Levy.project,Fin.sum_univ_two,pairB,Matrix.cons_val_zero,
      Matrix.cons_val_one,one_mul]
    rfl
  unfold M likelihood
  rw [he',pair_formula j p (hj t ω) (hh t ω),← Real.exp_add]
  congr 1
  ring

#print axioms pair_formula
#print axioms pair_density
end DotBias6
