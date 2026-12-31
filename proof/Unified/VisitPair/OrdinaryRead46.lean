import Unified.Laplace30.VisitActual
import Unified.VisitPair.Family

/-! Ordinary time-one observations of the same physical ordered pair.
The heat and mass readings are those in the original V8 sampling units. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section

namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open Laplace30 (Regularization SchemeTerminal Terminal Test obs value payoff
  terminal_family_B106 scheme_data all_borel_order value_nn uniform_small
  compact_loss_production cutoff cutoff_pos SmallAt)
open Laplace30.Coarse (modified modified_test modified_obs windowOne windowTest window_test)
open Laplace30.Coarse.FirstVisit (uniform_actual actual_laplace_order)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w j
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {α γ H C₂ c C e : ℝ}

def ordinaryReg (b : Strong.Fixed α) : Regularization α :=
  ⟨b.ξ,b.pos,b.A,b.interval,b.bounded,b.full⟩

theorem heat_zero (H : ℝ) (μ : State) :
    heat H 0 μ = obs (heatKernel H) μ := by
  simp only [heat,HeatStart.evolve,zero_sub,heatKernel_neg,obs]

theorem cut_reading (c : ℝ) : cutTest c = obs (windowTest unit c) := by
  funext μ
  rw [cutTest,obs,windowTest,integral_indicator unit_meas,setIntegral_const,smul_eq_mul,
    ← mul_div_assoc,mul_one]
  rfl

theorem first_reading (hH : 0 < H) (ε : ℝ) :
    firstTest H ε = obs (modified H ε) := by
  funext μ
  rw [firstTest,modified_obs hH,heat_zero,windowOne,Real.ball_eq_Ioo]
  change mass unit μ + ε * obs (heatKernel H) μ =
    obs (windowTest unit 1) μ + ε * obs (heatKernel H) μ
  rw [← cut_reading,cutTest,div_one]

theorem physical_readings (ok : RootAux.Admissible α γ) (t : Trial.{w} α γ)
    {K : Terminal} (hs : SchemeTerminal.{w} (ordinaryReg t.b) γ 1 K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    lap t.P t.Y 1 (obs f) = value K f t.μ ∧
    inc t.P t.X t.Y 1 (obs f) = Laplace30.delta K f t.μ t.ν := by
  have mp : Measurable (payoff f) := hf.obs_meas.neg.exp
  have mx := ((scheme_data t.x).adapted 1).mono (t.F.le 1) le_rfl
  have my := ((scheme_data t.y).adapted 1).mono (t.F.le 1) le_rfl
  have ly : lap t.P t.Y 1 (obs f) = value K f t.μ := by
    rw [value,hs.map_B106 ok t.y,integral_map my.aemeasurable mp.aestronglyMeasurable]
    rfl
  refine ⟨ly,?_⟩
  rw [inc,ly,Laplace30.delta]
  congr 1
  rw [value,hs.map_B106 ok t.x,integral_map mx.aemeasurable mp.aestronglyMeasurable]
  rfl

/-- One positive slope for all ordinary starts, including the zero
increment. No restriction on ξ or the active interval beyond the scheme. -/
theorem physical_modified (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : Trial.{w} α γ,
      heat (2*H+4) 0 t.μ ≤ C₂ → ∀ ε ∈ Icc (0:ℝ) 1,
        A * total t.ν ≤ inc t.P t.X t.Y 1 (firstTest H ε) := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have hh : 0 < H := lt_of_lt_of_le (by norm_num) hH
  obtain ⟨A,hA,bound⟩ := uniform_actual.{w} ha hg hH C₂
  refine ⟨A,hA,?_⟩
  intro t hm ε he
  obtain ⟨K,hs,_⟩ := terminal_family_B106 t.d (ordinaryReg t.b) ok 1
  rw [first_reading hh,(physical_readings ok t hs (modified_test hh he.1)).2]
  rw [heat_zero] at hm
  exact bound _ K hs t.μ t.ν hm t.supp t.size ε he

end Unified.VisitPair.FirstSampling
