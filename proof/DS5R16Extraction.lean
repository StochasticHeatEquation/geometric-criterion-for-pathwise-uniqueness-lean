import DS5R16Meshes
import DS5MarkedExistence
import DS5WhiteExistence

/-! The cutoff, trials, rectangular weights and joint terminal observation
    use a single increasing extraction of the real regularized experiments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open DS5.Grid DS5.Detection DS5.Grid.AtTwoProof
open G23.JointLaw (Space)
open scoped NNReal ENNReal
namespace DS5.RealRows
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {ρ γ : ℝ} {j : Stable.Index}

open DS5.V10
theorem white_supply {μ : State} (hμ : μ ≠ 0)
    (ok : RootAux.Admissible 2 γ)
    (raw : WhiteMeshes.{u,w} γ ρ μ) :
    WhiteSupply.{u,w,u} γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ
  obtain ⟨b,A,hb,hA,draw⟩ := raw r β q H hr hu hlo hhi hq hH hβ
  refine ⟨b,A,hb,hA,?_⟩
  intro R η K₀ f g hR hη hK pos
  obtain ⟨K,D,hk,Z,X,T,N,L,p₀,m₀,σ,le,hp,hm,hs,mesh,run,rect⟩ :=
    draw R η K₀ (fineXi f) (farRadius g) hR hη hK (threshold_pos pos)
  obtain ⟨φ,S,V,Y,y,hφ,small,sol,joint⟩ :=
    white_trial_limit (Z:=Z) (X:=X) (T:=T) (W:=N) ok hμ hs hη mesh run
  refine ⟨K,D,hk,fun i => Z (φ i),fun i => X (φ i),fun i => T (φ i),fun i => N (φ i),
    L,p₀,m₀,σ,S,V,Y,y,le,hp,hm,hs,mesh.comp hφ.tendsto_atTop,?_,?_,sol,?_⟩
  · exact fun i _ => white_keep (run (φ i) (small i))
  · exact fun i _ => rect (φ i) (small i)
  · exact joint

theorem marked_supply {μ : State} (hμ : μ ≠ 0)
    (ok : RootAux.Admissible j.val γ)
    (raw : MarkedMeshes.{u,w} j γ ρ μ) :
    MarkedSupply.{u,w,u} j γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ
  obtain ⟨b,A,hb,hA,draw⟩ := raw r β q H hr hu hlo hhi hq hH hβ
  refine ⟨b,A,hb,hA,?_⟩
  intro R η K₀ f g hR hη hK pos
  obtain ⟨K,D,hk,Z,X,T,N,L,p₀,m₀,σ,B₀,le,hp,hm,hs,mesh,run,rect⟩ :=
    draw R η K₀ (fineXi f) (farRadius g) hR hη hK (threshold_pos pos)
  obtain ⟨φ,S,V,Y,y,hφ,small,sol,joint⟩ :=
    mark_trial_limit (Z:=Z) (X:=X) (T:=T) (N:=N) ok hμ hs hη mesh run
  refine ⟨K,D,hk,fun i => Z (φ i),fun i => X (φ i),fun i => T (φ i),fun i => N (φ i),
    L,p₀,m₀,σ,B₀,S,V,Y,y,le,hp,hm,hs,mesh.comp hφ.tendsto_atTop,?_,?_,sol,?_⟩
  · exact fun i _ => marked_keep (run (φ i) (small i))
  · exact fun i _ => rect (φ i) (small i)
  · exact atTwo_to_mass joint

#print axioms white_supply
#print axioms marked_supply
end DS5.RealRows
