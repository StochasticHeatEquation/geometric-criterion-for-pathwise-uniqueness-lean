import Unified.Theory15.WeakRecord
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Terminal laws and bounded Borel Laplace observations on the original
weak finite-measure space. The coefficient and time are fixed by the law. -/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace Unified.Laplace30

abbrev State := FiniteMeasure ℝ
abbrev Terminal := State → Measure State

def mass (μ : State) := μ.toMeasure.real univ
def obs (f : ℝ → ℝ) (μ : State) := ∫ x, f x ∂μ.toMeasure
def payoff (f : ℝ → ℝ) (μ : State) := exp (-(obs f μ))
def value (P : Terminal) (f : ℝ → ℝ) (μ : State) := ∫ η, payoff f η ∂P μ
def delta (P : Terminal) (f : ℝ → ℝ) (μ ν : State) := value P f μ - value P f (μ+ν)

structure Test (f : ℝ → ℝ) (L : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ L

variable {f : ℝ → ℝ} {L : ℝ}

theorem mass_nonneg (μ : State) : 0 ≤ mass μ := measureReal_nonneg

theorem mass_cont : Continuous mass := by
  have e : mass = fun μ => Theory15.weakRead μ 0 := by
    funext μ
    exact (Theory15.weakRead_mass μ).symm
  rw [e]
  exact (continuous_apply 0).comp Theory15.weakRead_cont

theorem mass_eq (μ : State) : mass μ = (μ.mass : ℝ) := by
  unfold mass Measure.real
  rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

theorem Test.int (hf : Test f L) (μ : State) : Integrable f μ.toMeasure :=
  .of_bound hf.measurable.aestronglyMeasurable L
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bound x)

theorem Test.obs_meas (hf : Test f L) : Measurable (obs f) := by
  have h : Measurable (fun μ : State => μ.toMeasure) := measurable_subtypeVal
  unfold obs
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf.int _)]
  exact ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp h).ennreal_toReal.sub
    ((Measure.measurable_lintegral hf.measurable.neg.ennreal_ofReal).comp h).ennreal_toReal

theorem Test.obs_nn (hf : Test f L) (μ : State) : 0 ≤ obs f μ := integral_nonneg hf.nonneg

theorem Test.obs_bound (hf : Test f L) (μ : State) : obs f μ ≤ L * mass μ := by
  calc
    _ ≤ ∫ _ : ℝ, L ∂μ.toMeasure := integral_mono (hf.int μ) (integrable_const _) hf.bound
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]; rfl

theorem Test.payoff_le (hf : Test f L) (μ : State) : payoff f μ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (hf.obs_nn μ))

theorem Test.payoff_int (hf : Test f L) (Q : Measure State) [IsFiniteMeasure Q] :
    Integrable (payoff f) Q := by
  refine .of_bound (hf.obs_meas.neg.exp).aestronglyMeasurable 1 ?_
  filter_upwards with μ
  rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
  exact hf.payoff_le μ

theorem value_nn (P : Terminal) (f : ℝ → ℝ) (μ : State) : 0 ≤ value P f μ :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem Test.value_le (hf : Test f L) (P : Terminal) (μ : State)
    [IsProbabilityMeasure (P μ)] : value P f μ ≤ 1 := by
  simpa [value] using (integral_mono (hf.payoff_int (P μ)) (integrable_const 1) hf.payoff_le)

theorem Test.loss_le_mean (hf : Test f L) (P : Terminal) (μ : State)
    [IsProbabilityMeasure (P μ)] (hi : Integrable (obs f) (P μ)) :
    1 - value P f μ ≤ ∫ η, obs f η ∂P μ := by
  have hm := integral_mono ((integrable_const (1:ℝ)).sub (hf.payoff_int (P μ))) hi
    (fun η => show (1:ℝ) - payoff f η ≤ obs f η by
      unfold payoff
      linarith [Real.add_one_le_exp (-(obs f η))])
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (integrable_const _) (hf.payoff_int (P μ))] at hm
  simpa [value] using hm

def massPayoff (L : ℝ) : ℝ →ᵇ ℝ :=
  ⟨⟨fun x => exp (-(max L 0 * max x 0)), by fun_prop⟩,
    by
      refine ⟨2, fun x y => ?_⟩
      change dist (exp (-(max L 0 * max x 0))) (exp (-(max L 0 * max y 0))) ≤ 2
      rw [Real.dist_eq, abs_le]
      have hx := exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (le_max_right L 0) (le_max_right x 0)))
      have hy := exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (le_max_right L 0) (le_max_right y 0)))
      constructor <;> linarith [exp_pos (-(max L 0*max x 0)), exp_pos (-(max L 0*max y 0))]⟩

theorem Test.value_ge_mass (hf : Test f L) (P : Terminal) (μ : State)
    [IsProbabilityMeasure (P μ)] :
    (∫ η, massPayoff L (mass η) ∂P μ) ≤ value P f μ := by
  letI := Theory15.stateBorel
  have hi : Integrable (fun η => massPayoff L (mass η)) (P μ) :=
    .of_bound ((massPayoff L).continuous.comp mass_cont).aestronglyMeasurable
      ‖massPayoff L‖ (ae_of_all _ fun η => (massPayoff L).norm_coe_le_norm _)
  refine integral_mono hi (hf.payoff_int (P μ)) fun η => ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (hf.obs_bound η).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
    (mass_nonneg _) (le_max_right _ _))

end Unified.Laplace30
