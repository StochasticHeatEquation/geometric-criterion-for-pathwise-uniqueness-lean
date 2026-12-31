import L14Term.Observed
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


def endpoint (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (M : Fin 2 → FM)
    (R : ℕ → Family.{0} 2) :=
  (∀ k, Tendsto (fun n => terminalDist (R n) k) atTop (𝓝 (marginal hg (M k)))) ∧
    ∃ (q : ℕ → Coupling) (p : Coupling),
      (∀ n, (q n).toMeasure = (R n).S.P.map
        (fun ω => ((R n).Y 0 1 ω,(R n).Y 1 1 ω))) ∧
      (∀ n, Connects (terminalDist (R n) 0) (terminalDist (R n) 1) (q n)) ∧
      Tendsto q along (𝓝 p) ∧ Connects (marginal hg (M 0)) (marginal hg (M 1)) p

theorem white_endpoint (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    (M : Fin 2 → FM) (le : (M 1).toMeasure ≤ (M 0).toMeasure) :
    ∃ R : ℕ → Family.{0} 2, ∃ W : ∀ n, WhiteNoise (R n).S.P (R n).S.ℱ,
      (∀ n k, ClockRoot.WhiteEquation (W n) (white_scheme n) γ (M k) ((R n).Y k) ((R n).v k)) ∧
      (∀ n, ∀ᵐ ω ∂(R n).S.P, OrderedPaths M (R n).Y ω) ∧ endpoint (i:=none) hg M R := by
  obtain ⟨R,W,eq,ord⟩ := white_stages hg M white_scheme
  have lim := white_all_limit (r:=R) (ν:=fun _ => M) (μ:=M) hg
    (white_exhaustion ⟨by norm_num,le_rfl,hg.1,hg.2⟩) (fun _ => tendsto_const_nhds) W eq
  refine ⟨R,W,eq,ord,lim,observed_joint (i:=none) M le hg ?_ ord lim⟩
  intro n k
  obtain ⟨d,_⟩ := eq n k
  exact (d.adapted 1).mono ((R n).S.ℱ.le 1) le_rfl

theorem jump_endpoint (e : Stable.Index) (hg : 1 / e.val ≤ γ ∧ γ < 1)
    (M : Fin 2 → FM) (le : (M 1).toMeasure ≤ (M 0).toMeasure) :
    ∃ R : ℕ → Family.{0} 2, ∃ W : ∀ n, Stable.MarkedPRM e (R n).S.P (R n).S.ℱ,
      (∀ n k, ClockRoot.MarkedEquation (W n) (jump_scheme e n) γ (M k) ((R n).Y k) ((R n).v k)) ∧
      (∀ n, ∀ᵐ ω ∂(R n).S.P, OrderedPaths M (R n).Y ω) ∧ endpoint (i:=some e) hg M R := by
  obtain ⟨R,W,eq,ord⟩ := jump_stages e hg M (jump_scheme e)
  have lim := jump_all_limit (r:=R) (ν:=fun _ => M) (μ:=M) (e:=e) hg
    (jump_exhaustion e ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩)
    (fun _ => tendsto_const_nhds) W eq
  refine ⟨R,W,eq,ord,lim,observed_joint (i:=some e) M le hg ?_ ord lim⟩
  intro n k
  obtain ⟨d,_⟩ := eq n k
  exact (d.adapted 1).mono ((R n).S.ℱ.le 1) le_rfl

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.white_endpoint
#print axioms SHEUnified.L14Term.jump_endpoint
