import Unified.Local18.WindowMartingale
import Mathlib.Probability.Martingale.OptionalSampling

/-! The restarted martingale is a martingale under the restricted
measure. Sampling therefore retains the factor P(alive), also when
that event is null. -/
noncomputable section
open MeasureTheory Set Filter Topology
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem sample_window (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b R : ℝ) (n : ℕ) {E : Set Ω} (me : MeasurableSet[F (stepIndex n 0)] E)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime (stepFiltration F n) τ)
    (bounded : ∀ ω, τ ω ≤ ((stepTime n).toNNReal : WithTop ℝ≥0))
    (count : (range τ).Countable) :
    IntegrableOn (stoppedValue (backwardWindow X a b R n) τ) E P ∧
    (∫ ω in E, stoppedValue (backwardWindow X a b R n) τ ω ∂P) =
      ∫ ω in E, heatCharge a b R n (X (1-stepTime n).toNNReal ω) ∂P := by
  have h := window_martingale p ad init fixed a b R n me
  have e := h.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range ht bounded count
  have v := h.setIntegral_eq (show (0:ℝ≥0) ≤ (stepTime n).toNNReal from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,backward_start] at v
  exact ⟨integrable_condExp.congr e.symm,(integral_congr_ae e).trans
    ((integral_condExp (ht.measurableSpace_le_of_le bounded)).trans v.symm)⟩

theorem index_early (n : ℕ) {s : ℝ≥0} (h : (s:ℝ) ≤ stepTime n / 2) :
    (stepIndex n s : ℝ) = 1-stepTime n+s ∧ (stepIndex n s : ℝ) < 1 := by
  have ht : 1-stepTime n+s < 1 := by linarith [stepTime_pos n]
  rw [stepIndex,NNReal.coe_min,NNReal.coe_one,
    Real.coe_toNNReal _ (add_nonneg (sub_nonneg.mpr (stepTime_le n)) s.coe_nonneg),
    min_eq_left ht.le]
  exact ⟨rfl,ht⟩

theorem index_next (n : ℕ) {s : ℝ≥0} (h : (s:ℝ) ≤ stepTime n / 2) :
    stepIndex n s ≤ stepIndex (n+1) 0 := by
  have h0 : ((0:ℝ≥0):ℝ) ≤ stepTime (n+1) / 2 := (half_pos (stepTime_pos _)).le
  rw [← NNReal.coe_le_coe,(index_early n h).1,(index_early (n+1) h0).1,NNReal.coe_zero]
  have eq : stepTime (n+1) = stepTime n / 2 := by rw [stepTime, stepTime, pow_succ, div_eq_mul_inv]
  linarith

/-- At an intermediate cut, keep any event from the past containing
the paths surviving the whole step. The same bound then holds after
averaging over the first half of the remaining interval. -/
theorem earlier_mean (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P) (a b R : ℝ)
    (n : ℕ) {s : ℝ≥0} (h : (s:ℝ) ≤ stepTime n / 2)
    {E A : Set Ω} (ma : MeasurableSet[F (stepIndex n s)] A) (sub : E ⊆ A) :
    (∫ ω in E, heatCharge a b R (n+1) (X (1-stepTime (n+1)).toNNReal ω) ∂P) ≤
      ∫ ω in A, heatRead (heatWindow a b R (n+1)) (stepTime n-s) (X (stepIndex n s) ω) ∂P := by
  let J := heatWindow a b R (n+1)
  have mj : MeasurableSet J := measurableSet_Ioo
  have e := reading_conditional p ad init fixed mj (index_next n h) (index_le (n+1) 0) ma
  have hi := reading_integrable p ad init mj (index_le (n+1) 0)
  have r := (backward_read X a b R (n+1) 0).symm.trans (backward_start X a b R (n+1))
  have eq : (fun ω => reading J (stepIndex (n+1) 0) (X (stepIndex (n+1) 0) ω)) =
      fun ω => heatCharge a b R (n+1) (X (1-stepTime (n+1)).toNNReal ω) := r
  rw [eq] at hi e
  have v := index_early n h
  have aeq : 1-(stepIndex n s:ℝ) = stepTime n-s := by rw [v.1]; ring
  simp only [reading,ite_eq_left v.2,aeq] at e
  refine le_trans ?_ e.symm.le
  refine setIntegral_mono_set hi.integrableOn ?_ (ae_of_all _ fun _ hw => sub hw)
  exact ae_of_all _ fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
    SheTheorem.heatKernel_nonneg _ _

end Unified.Local18
