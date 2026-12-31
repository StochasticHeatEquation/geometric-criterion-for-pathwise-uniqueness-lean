import Unified.L15Boundary.Supply

/-! Compose the existing L17 physical thresholds and application.
The limit is chosen *after* the thresholds in each branch. -/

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

set_option maxHeartbeats 4000000 in
theorem white_separate {γ k β H q b A : ℝ} {μ : State} {hq : 2 < q}
    (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1) (hk : k = power 2 γ)
    (hh : k+1/2 < H) (gap : q*H < β) (hb : 0 < b) (hA : 0 < A)
    (growth : PhysicalGrowth WhiteEstimate γ b A k H)
    (available : WhiteSupply.{u,w,v} γ k β H q b A hq μ) :
    WhiteSeparation.{t} γ μ ∧ ¬ Gaussian.PathwiseUnique.{t} γ μ := by
  obtain ⟨R,η,ξ₀,R₀,hR,hη,pos,prep⟩ :=
    white_prepare.{u,w} (a := k+1/2) (β := β) (hq := hq) hA.le growth
  obtain ⟨K₀,hK,loss⟩ := DS5.Cut.uniform_K hq hA.le
  obtain ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,σ,hs,hm,hsig,mesh,stage,rectangle,
    Ω,m,P,pr,F,fc,fr,N,Y,x,sol,law⟩ := available R η K₀ ξ₀ R₀ hR hη hK pos
  have result : detected P (whiteInput N) Y ∧
      WhiteSeparation.{t} γ μ ∧ ¬ Gaussian.PathwiseUnique.{t} γ μ := by
    refine white_application (ξ₀ := ξ₀) (R₀ := R₀)
      sol hg hk rfl hh gap hb hA hR hs (lt_min hsig hη) hm (loss K big).2 mesh G ?_ rectangle law
    intro i small
    exact prep (Z i) (X i) (T i) (G i) p₀ μ (lt_min_iff.mp small).2.le (stage i small)
  exact result.2

set_option maxHeartbeats 4000000 in
theorem mark_separate (j : Stable.Index) {γ k β H q b A : ℝ} {μ : State} {hq : 2 < q}
    (hg : 1 / (j.val:ℝ) ≤ γ ∧ γ < 1) (hk : k = power j.val γ)
    (hh : k+1/2 < H) (gap : q*H < β) (hb : 0 < b) (hA : 0 < A)
    (growth : PhysicalGrowth (MarkEstimate j) γ b A k H)
    (available : MarkSupply.{u,w,v} j γ k β H q b A hq μ) :
    JumpSeparation.{t} j γ μ ∧ ¬ JumpPathwiseUnique.{t} j γ μ := by
  obtain ⟨R,η,ξ₀,R₀,hR,hη,pos,prep⟩ :=
    mark_prepare.{u,w} (a := k+1/2) (β := β) (hq := hq) j hA.le growth
  obtain ⟨K₀,hK,loss⟩ := DS5.Cut.uniform_K hq hA.le
  obtain ⟨K,big,hp,D,Z,X,T,G,L,p₀,m₀,σ,B₀,hs,hm,hsig,mesh,stage,rectangle,
    Ω,m,P,pr,F,fc,fr,N,Y,x,sol,law⟩ := available R η K₀ ξ₀ R₀ hR hη hK pos
  have result : detected P (augment P (allCounts N)) Y ∧
      JumpSeparation.{t} j γ μ ∧ ¬ JumpPathwiseUnique.{t} j γ μ := by
    refine mark_application (B₀ := B₀) (ξ₀ := ξ₀) (R₀ := R₀)
      sol hg hk rfl hh gap hb hA hR hs (lt_min hsig hη) hm (loss K big).2 mesh G ?_ rectangle law
    intro i small
    exact prep (Z i) (X i) (T i) (G i) p₀ B₀ μ (lt_min_iff.mp small).2.le (stage i small)
  exact result.2

end SHEUnified.PairFive.Separate
