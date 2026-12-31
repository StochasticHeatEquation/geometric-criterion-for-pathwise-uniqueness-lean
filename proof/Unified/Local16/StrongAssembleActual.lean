import Unified.Local16.StrongKernel
import Unified.Local16.StrongWhiteActual
import Unified.Local16.StrongSamplesActual

/- Assemble the path-first laws of G23 with the original same-driver
constructions. No joint measurable choice of reference experiments is
required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance assembly_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
open G23.JointLaw (Joint law path path_meas path_agrees WhiteLaw MarkedLaw
  WhiteData MarkedData white_meas whiteRecord IsKernel)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Couple (Core Realizes)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {γ : ℝ}
variable {δ : Stable.Index}

theorem white_pairs (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    HasOrderedPair (WhiteLaw.{0} b.regular γ) := by
  intro μ ν hle
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨S,_,W,X,u,hx,ho⟩ := white_common M b h
  have hw (i) : WhiteLaw.{0} b.regular γ (M i) (law S.P (M i) (X i) (whiteRecord W)) :=
    ⟨h,S,W,X i,u i,⟨(hx i).data,(hx i).equation⟩,rfl⟩
  refine ⟨S.Ω,S.m,S.P,S.prob,whiteRecord W,path μ (X false),path ν (X true),white_meas W,
    path_meas (hx false).data,path_meas (hx true).data,
    swap_sample (hx false).data (white_meas W) (hw false),
    swap_sample (hx true).data (white_meas W) (hw true),?_⟩
  filter_upwards [ho,path_agrees (hx false).data,path_agrees (hx true).data] with w h h1 h2 t
  change ((path (M false) (X false) w).val t).toMeasure ≤
    ((path (M true) (X true) w).val t).toMeasure
  rw [h1 t,h2 t]
  exact h false true hle t

theorem marked_pairs (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    HasOrderedPair (MarkedLaw.{0} (α:=δ) b.regular γ) := by
  intro μ ν hle
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨S,_,D,X,u,hx,ho⟩ := marked_common M δ b h
  have hw (i) : MarkedLaw.{0} (α:=δ) b.regular γ (M i) (law S.P (M i) (X i) (fullArray D .all)) :=
    ⟨h,S,D,X i,u i,⟨(hx i).data,(hx i).equation⟩,rfl⟩
  have hn := fullArray_meas_filtered D .all
  refine ⟨S.Ω,S.m,S.P,S.prob,fullArray D .all,path μ (X false),path ν (X true),hn,
    path_meas (hx false).data,path_meas (hx true).data,
    swap_sample (hx false).data hn (hw false),swap_sample (hx true).data hn (hw true),?_⟩
  filter_upwards [ho,path_agrees (hx false).data,path_agrees (hx true).data] with w h h1 h2 t
  change ((path (M false) (X false) w).val t).toMeasure ≤
    ((path (M true) (X true) w).val t).toMeasure
  rw [h1 t,h2 t]
  exact h false true hle t

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_pairs
#print axioms Unified.Local16.Strong.white_pairs
#check @Unified.Local16.Strong.marked_pairs
#print axioms Unified.Local16.Strong.marked_pairs
