import Unified.Local17.KernelScale
import Unified.Local18.ActualSurvival
import Unified.Local18.Absorbing
import Unified.Local16.True
import Unified.ResolveSemigroup

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory03
open Local17.Physical

universe v

/-- Supply exactly the compensated driver and root clock of the jump estimate. -/
theorem power_root_rule (a : Stable.Index) : Local18.rootRule.{v} a := by
  intro Ω m P pr F ic ir N H I hi hc
  exact Local16.root_martingale (H := H) hi hc

/-- Constants precede the choice of initial state and stochastic basis. -/
theorem power_unit_survival {K : Law} {α γ : ℝ} (h : actualLaw.{v} K α γ) :
    ∃ D R : ℝ, 0 < D ∧ 4 ≤ R ∧ Local18.unitIntervalSurvival (K 1) D R := by
  have hz := (actual_states h).2.2 1
  rcases h with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
  · obtain ⟨R,D,hR,hD,hs⟩ := Local18.white_survival.{v} hg
    refine ⟨D,R,hD,hR,Local18.survival_of_nonzero hz ?_⟩
    intro μ hm s t hst
    obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex μ hm
    have H := hs sol s t hst
    rw [Shift.white_from_state (Shift.white_start_iff.mp sol).2] at H
    exact H
  obtain ⟨R,D,hR,hD,hs⟩ := Local18.jump_survival hg (power_root_rule.{v} a)
  refine ⟨D,R,hD,hR,Local18.survival_of_nonzero hz ?_⟩
  intro μ hm s t hst
  obtain ⟨Ω,m,P,pr,F,ir,ic,N,X,u,sol⟩ := ex μ hm
  have H := hs sol s t hst
  rw [Shift.jump_from_state (Shift.jump_start_iff.mp sol).2] at H
  exact H

#check power_root_rule
#print axioms power_root_rule
#check power_unit_survival
#print axioms power_unit_survival
end Unified.Theory03
