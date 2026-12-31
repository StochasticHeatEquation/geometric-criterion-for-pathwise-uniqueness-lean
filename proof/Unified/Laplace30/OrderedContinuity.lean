import Unified.Laplace30.FixedContinuity

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open G23.JointLaw (Block Joint Positive FixedLimit read law_read WhiteLaw MarkedLaw law whiteRecord)
open Group17.StableArray (fullArray fullArray_meas_filtered)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

universe u
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : TopologicalSpace.PseudoMetrizableSpace State :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 210000
variable {α γ L : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}

theorem continuity_white {r : Regularization 2}
    (hs : SchemeTerminal.{u} r γ T P) (ok : RootAux.Admissible 2 γ) (ht : 0 < T)
    (hf : Test f L) (cf : Continuous f) :
    Continuous (value P f) := by
  refine continuous_from_fixed (G23.FixedProjection.white_fixed_limit.{u} r.regular γ)
    ?_ ht ?_ hf cf
  · intro μ
    obtain ⟨q,W,hW,_⟩ := white_terminal hs μ
    exact ⟨law q.S.P μ (q.Y 0) (whiteRecord W),ok,q.S,W,q.Y 0,q.v 0,hW,rfl⟩
  · rintro μ _ ⟨_,S,W,X,a,hx,rfl⟩ s i hi
    have eq : SchemePath (.white W) r.scheme γ μ X a :=
      ⟨⟨ok.power,ok.sub⟩,hx.choose,hx.choose_spec⟩
    rw [projected_law (S := S) (G23.JointLaw.white_meas W) hx.choose s i,hi]
    exact (hs.map_B106 ok eq).symm

theorem continuity_marked (δ : Stable.Index) {r : Regularization δ.val}
    (hs : SchemeTerminal.{u} r γ T P) (ok : RootAux.Admissible δ.val γ) (ht : 0 < T)
    (hf : Test f L) (cf : Continuous f) :
    Continuous (value P f) := by
  refine continuous_from_fixed (G23.FixedProjection.marked_fixed_limit.{u}
    (α := δ) r.regular γ) ?_ ht ?_ hf cf
  · intro μ
    obtain ⟨q,N,hN,_⟩ := marked_terminal δ hs μ
    exact ⟨law q.S.P μ (q.Y 0) (fullArray N .all),ok,q.S,N,q.Y 0,q.v 0,hN,rfl⟩
  · rintro μ _ ⟨_,S,N,X,a,hx,rfl⟩ s i hi
    have eq : SchemePath (.marked N) r.scheme γ μ X a :=
      ⟨⟨ok.power,ok.sub⟩,hx.choose,hx.choose_spec⟩
    rw [projected_law (S := S) (fullArray_meas_filtered N .all) hx.choose s i,hi]
    exact (hs.map_B106 ok eq).symm

theorem SchemeTerminal.continuous_value (hs : SchemeTerminal.{u} r γ T P)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ht : 0 < T) (hf : Test f L) (cf : Continuous f) :
    Continuous (value P f) := by
  rcases ha.2.eq_or_lt with e | h
  · subst α
    exact continuity_white hs ⟨ha.1,ha.2,hg.1,hg.2⟩ ht hf cf
  · exact continuity_marked ⟨α,ha.1,h⟩ hs ⟨ha.1,ha.2,hg.1,hg.2⟩ ht hf cf

end Unified.Laplace30
