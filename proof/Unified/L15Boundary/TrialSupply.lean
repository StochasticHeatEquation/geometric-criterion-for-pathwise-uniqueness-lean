import L28AtTwo.Trials
import Unified.L15Boundary.SameDriver

/-! No assumed limiting solution or terminal law. The direct joint
extraction preserves each experiment and its rectangle on the same indices. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16 DS5.Grid.AtTwoProof
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512



def WhiteTrials (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
    (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ)
      (Z : ℕ → Stage.{u,w} q H (k+1/2) β K A D hq hk)
      (X : ∀ i, Paths.Process (Z i).Ω)
      (T : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (G : ∀ i, GaussianAt (Z i)) (L : ℝ≥0) (p₀ m₀ σ : ℝ),
      0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
      (∀ i, (Z i).h < min σ η →
        WhiteExperiment (Z i) (X i) (T i) (G i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ) ∧
      (∀ i, (Z i).h < min σ η → Rectangle (Z i) (T i) L m₀)

def MarkTrials (j : Stable.Index) (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
    (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ)
      (Z : ℕ → Stage.{u,w} q H (k+1/2) β K A D hq hk)
      (X : ∀ i, Paths.Process (Z i).Ω)
      (T : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (G : ∀ i, PoissonAt j (Z i)) (L : ℝ≥0) (p₀ m₀ σ B₀ : ℝ),
      0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
      (∀ i, (Z i).h < min σ η →
        MarkExperiment (Z i) (X i) (T i) (G i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ B₀ μ) ∧
      (∀ i, (Z i).h < min σ η → Rectangle (Z i) (T i) L m₀)

variable {γ k β H q b A : ℝ} {hq : 2 < q} {μ : State} {j : Stable.Index}

theorem white_supply_from_trials (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hm : μ ≠ 0)
    (experiments : WhiteTrials.{u,w} γ k β H q b A hq μ) :
    WhiteSupply.{u,w,u} γ k β H q b A hq μ := by
  intro R η K₀ f g hR hη hK hfg
  obtain ⟨K,big,hp,D,Z,X,T,W,L,p₀,m₀,σ,hs,hpos,hσ,mesh,run,rect⟩ :=
    experiments R η K₀ (fineXi f) (farRadius g) hR hη hK (threshold_pos hfg)
  have ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  obtain ⟨φ,S,B,Y,y,hφ,small,sol,joint⟩ := white_trial_limit ok hm hσ hη mesh run
  refine ⟨K,big,hp,D,fun i => Z (φ i),fun i => X (φ i),fun i => T (φ i),fun i => W (φ i),
    L,p₀,m₀,σ,hs,hpos,hσ,mesh.comp hφ.tendsto_atTop,?_,fun i _ => rect (φ i) (small i),
    S.Ω,S.m,S.P,S.prob,S.ℱ,S.complete,S.rc,B,Y,y,sol,joint⟩
  intro i _
  let _ := (Z (φ i)).m
  let _ := (Z (φ i)).pr
  let _ := (Z (φ i)).fc
  let _ := (Z (φ i)).rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,driver,rows⟩ := run (φ i) (small i)
  exact ⟨idx,edit,J,hj,reg,x,keep_room (Z (φ i)).hh room,path,driver,rows⟩

theorem mark_supply_from_trials (hg : 1/j.val ≤ γ ∧ γ < 1) (hm : μ ≠ 0)
    (experiments : MarkTrials.{u,w} j γ k β H q b A hq μ) :
    MarkSupply.{u,w,u} j γ k β H q b A hq μ := by
  intro R η K₀ f g hR hη hK hfg
  obtain ⟨K,big,hp,D,Z,X,T,N,L,p₀,m₀,σ,B₀,hs,hpos,hσ,mesh,run,rect⟩ :=
    experiments R η K₀ (fineXi f) (farRadius g) hR hη hK (threshold_pos hfg)
  have ok : RootAux.Admissible j.val γ := ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩
  obtain ⟨φ,S,B,Y,y,hφ,small,sol,joint⟩ := mark_trial_limit ok hm hσ hη mesh run
  refine ⟨K,big,hp,D,fun i => Z (φ i),fun i => X (φ i),fun i => T (φ i),fun i => N (φ i),
    L,p₀,m₀,σ,B₀,hs,hpos,hσ,mesh.comp hφ.tendsto_atTop,?_,fun i _ => rect (φ i) (small i),
    S.Ω,S.m,S.P,S.prob,S.ℱ,S.complete,S.rc,B,Y,y,sol,joint⟩
  intro i _
  let _ := (Z (φ i)).m
  let _ := (Z (φ i)).pr
  let _ := (Z (φ i)).fc
  let _ := (Z (φ i)).rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,driver,rows⟩ := run (φ i) (small i)
  exact ⟨idx,edit,J,hj,reg,x,keep_room (Z (φ i)).hh room,path,driver,rows⟩

theorem white_trials_of_supply (supply : WhiteSupply.{u,w,v} γ k β H q b A hq μ) :
    WhiteTrials.{u,w} γ k β H q b A hq μ := by
  intro R η K₀ f g hR hη hK hfg
  obtain ⟨K,big,hp,D,Z,X,T,W,L,p₀,m₀,σ,hs,hpos,hσ,mesh,run,rect,_⟩ :=
    supply R η K₀ f g hR hη hK hfg
  exact ⟨K,big,hp,D,Z,X,T,W,L,p₀,m₀,σ,hs,hpos,hσ,mesh,run,rect⟩

theorem mark_trials_of_supply (supply : MarkSupply.{u,w,v} j γ k β H q b A hq μ) :
    MarkTrials.{u,w} j γ k β H q b A hq μ := by
  intro R η K₀ f g hR hη hK hfg
  obtain ⟨K,big,hp,D,Z,X,T,N,L,p₀,m₀,σ,B₀,hs,hpos,hσ,mesh,run,rect,_⟩ :=
    supply R η K₀ f g hR hη hK hfg
  exact ⟨K,big,hp,D,Z,X,T,N,L,p₀,m₀,σ,B₀,hs,hpos,hσ,mesh,run,rect⟩

end SHEUnified.PairFive.Separate
