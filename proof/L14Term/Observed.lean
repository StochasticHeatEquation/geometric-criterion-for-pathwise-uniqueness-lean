import L14Term.Regular
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace SHEUnified.L14Term
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
attribute [local instance] ambient_polish ambientMeas ambientBorel
variable {m : ℕ} {i : Option Stable.Index} {γ : ℝ}
    {r : ℕ → Family.{0} m} {ν : ℕ → Fin m → FM} {μ : Fin m → FM}



open SHEUnified.Group12.Terminal
set_option maxHeartbeats 230000


def shift (n : ℕ) := (1:ℝ)/(n+1)

theorem shift_pos (n : ℕ) : 0 < shift n := by unfold shift; positivity

def white_scheme (n : ℕ) : Scheme 2 := .regularized (shift n) (shift_pos n) univ
  ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)

def jump_scheme (e : Stable.Index) (n : ℕ) : Scheme e.val :=
  .regularized (shift n) (shift_pos n) (Icc (-(n:ℝ)) n) ordConnected_Icc
    (fun _ => isCompact_Icc.isBounded) (fun h => (e.property.2.ne h).elim)

theorem white_exhaustion (ok : RootAux.Admissible 2 γ) :
    (config ok).Regime white_scheme .power :=
  G23.Coefficient.Parameters.Regime.exhausting (r:=config ok)
    shift shift_pos (fun _ => univ) (fun _ => ordConnected_univ)
    (fun _ h => (lt_irrefl (2:ℝ) h).elim) (fun _ _ => rfl)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ _ => .of_forall fun _ => subset_univ _)

theorem jump_exhaustion (e : Stable.Index) (ok : RootAux.Admissible e.val γ) :
    (config ok).Regime (jump_scheme e) .power := by
  refine G23.Coefficient.Parameters.Regime.exhausting (r:=config ok)
    shift shift_pos (fun n => Icc (-(n:ℝ)) n) (fun _ => ordConnected_Icc)
    (fun _ _ => isCompact_Icc.isBounded) (fun _ h => (e.property.2.ne h).elim)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_
  intro R _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  exact Icc_subset_Icc (neg_le_neg hn) hn

theorem observed_joint {R : ℕ → Family.{0} 2} (M : Fin 2 → FM)
    (le : (M 1).toMeasure ≤ (M 0).toMeasure)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (mY : ∀ n k, Measurable ((R n).Y k 1))
    (ord : ∀ n, ∀ᵐ ω ∂(R n).S.P, OrderedPaths M (R n).Y ω)
    (lim : ∀ k, Tendsto (fun n => terminalDist (R n) k) atTop (𝓝 (marginal hg (M k)))) :
    ∃ (q : ℕ → Coupling) (p : Coupling),
      (∀ n, (q n).toMeasure = (R n).S.P.map
        (fun ω => ((R n).Y 0 1 ω,(R n).Y 1 1 ω))) ∧
      (∀ n, Connects (terminalDist (R n) 0) (terminalDist (R n) 1) (q n)) ∧
      Tendsto q along (𝓝 p) ∧ Connects (marginal hg (M 0)) (marginal hg (M 1)) p := by
  let X (n : ℕ) := fun ω => ((R n).Y 0 1 ω,(R n).Y 1 1 ω)
  have mx n : Measurable (X n) := (mY n 0).prodMk (mY n 1)
  have pr n : IsProbabilityMeasure ((R n).S.P.map (X n)) :=
    (Measure.isProbabilityMeasure_map_iff (mx n).aemeasurable).mpr inferInstance
  let q (n : ℕ) : Coupling := ⟨(R n).S.P.map (X n),pr n⟩
  have links (n : ℕ) : Connects (terminalDist (R n) 0) (terminalDist (R n) 1) (q n) := by
    refine ⟨?_,?_,?_⟩
    · apply ProbabilityMeasure.toMeasure_injective
      rw [dist_eq _ _ (mY n 0)]
      exact Measure.map_map measurable_fst (mx n)
    · apply ProbabilityMeasure.toMeasure_injective
      rw [dist_eq _ _ (mY n 1)]
      exact Measure.map_map measurable_snd (mx n)
    exact (ae_map_iff (mx n).aemeasurable ordered_closed.measurableSet).mpr
      ((ord n).mono fun ω h => h 1 0 le 1)
  obtain ⟨p,hp,cp⟩ := joint_limit (lim 0) (lim 1) links
  exact ⟨q,p,fun _ => rfl,links,hp,cp⟩

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.white_exhaustion
#print axioms SHEUnified.L14Term.jump_exhaustion
#print axioms SHEUnified.L14Term.observed_joint
