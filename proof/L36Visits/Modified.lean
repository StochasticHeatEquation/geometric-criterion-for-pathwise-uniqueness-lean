import L36Visits.Prices
import DotL11OriginalIncrement

/- Read the modified Laplace increment on both members of the trial.
No endpoint term is discarded. The real bridge constants are shared
by white noise and the compensated marked driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w j i
variable {α γ H C₂ c C R B U : ℝ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
open Laplace30 (Test obs ofFixed terminal_family_B106 scheme_data payoff)
open Laplace30.Coarse (perturbed perturbed_obs perturbed_test perturbed_decay fullObservation)
open DotIntegrals.Localized (horizon)

open Laplace30.Coarse (modified modified_test visit_of_half)
open DotIntegrals.Localized.Link30.FixedGrid (actual_uniform_bridge)

theorem first_price (hH : 0 < H) (ε : ℝ) :
    firstTest H ε = obs (modified H ε) := by
  funext μ
  change _ = obs (perturbed 1 1 H ε) μ
  rw [full_at_zero zero_lt_one hH,div_one]
  rfl

theorem modified_physical (ok : RootAux.Admissible α γ) (hH : 32 ≤ H) :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E := by
  intro C₂ _
  obtain ⟨A,hA,h⟩ := visit_of_half.{w} (C₂:=C₂) ⟨ok.lower,ok.upper⟩
    ⟨ok.power,ok.sub⟩ hH (actual_uniform_bridge ok).unit
  refine ⟨A,1,hA,zero_lt_one,1,1,zero_lt_one,zero_lt_one,?_⟩
  intro t _ hm _ ε he
  obtain ⟨K,hs,law⟩ := terminal_family_B106 t.d (ofFixed t.b) ok 1
  have hpos : 0 < H := by linarith
  rw [pole_zero] at hm
  have g := h (ofFixed t.b) K hs t.μ t.ν hm t.supp t.size ε he
  have hp : Measurable (payoff (modified H ε)) :=
    (modified_test hpos he.1).obs_meas.neg.exp
  have mx := ((scheme_data t.x).adapted 1).mono (t.F.le 1) le_rfl
  have my := ((scheme_data t.y).adapted 1).mono (t.F.le 1) le_rfl
  unfold Laplace30.delta Laplace30.value at g
  rw [law _ t.X t.v t.x,law _ t.Y t.v' t.y,
    integral_map mx.aemeasurable hp.aestronglyMeasurable,
    integral_map my.aemeasurable hp.aestronglyMeasurable] at g
  rw [first_price hpos]
  exact g

theorem visits_physical (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H) :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ c C, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U := by
  obtain ⟨L,hL,sh⟩ := short_physical.{w} ok
  have h0 : 32 ≤ H := (le_max_left 32 _).trans hH
  have hα := ok.lower
  have hu := ok.upper
  have hg := ok.sub
  have ha : 0 ≤ powerIndex α γ + 1/2 := by
    have hn : 0 < 3-α := by linarith
    have hd : 0 < α-α*γ := by nlinarith
    unfold powerIndex
    positivity
  exact two_visits h0 ha (zero_le_one.trans hL) sh
    (modified_physical ok h0) (L11.original_local_input ok hH)

end Unified.VisitPair
