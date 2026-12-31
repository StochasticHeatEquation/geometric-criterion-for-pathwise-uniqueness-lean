import Unified.Local16.StrongAssembleActual
import Unified.Local16.StrongSamplesActual

/- Standard Borel cores of the actual Gaussian and marked reference spaces.
The old marginal is used to pull back null sets of the original completion. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Local16.Strong
open Couple (Core)
open G23.JointLaw (law WhiteLaw MarkedLaw WhiteData MarkedData Joint whiteRecord white_meas)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Group17.StableArray (fullArray fullArray_meas_filtered)
open Stable

variable {γ : ℝ} {δ : Index}

def WhiteReference (b : Fixed 2) (γ : ℝ) (μ : FiniteMeasure ℝ) :=
  ∃ (S : G23.JointLaw.Space.{0}) (_ : Core S.P) (W : WhiteNoise S.P S.ℱ)
    (X : Paths.Process S.Ω) (u : Paths.Field S.Ω), WhitePath W b.scheme γ μ X u

def MarkedReference (δ : Index) (b : Fixed δ.val) (γ : ℝ) (μ : FiniteMeasure ℝ) :=
  ∃ (S : G23.JointLaw.Space.{0}) (_ : Core S.P) (D : MarkedPRM δ S.P S.ℱ)
    (X : Paths.Process S.Ω) (u : Paths.Field S.Ω), MarkedPath D b.scheme γ μ X u

theorem white_source (b : Fixed 2) (h : RootAux.Admissible 2 γ) (μ : FiniteMeasure ℝ) :
    WhiteReference b γ μ := by
  obtain ⟨S,hc,W,X,u,hx,_⟩ := white_common (fun _ : Unit => μ) b h
  exact ⟨S,hc,W,X (),u (),hx ()⟩

theorem marked_source (δ : Index) (b : Fixed δ.val)
    (h : RootAux.Admissible δ.val γ) (μ : FiniteMeasure ℝ) : MarkedReference δ b γ μ := by
  obtain ⟨S,hc,D,X,u,hx,_⟩ := marked_common (fun _ : Unit => μ) δ b h
  exact ⟨S,hc,D,X (),u (),hx ()⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_source
#print axioms Unified.Local16.Strong.white_source
#check @Unified.Local16.Strong.marked_source
#print axioms Unified.Local16.Strong.marked_source
