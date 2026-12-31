import Unified.L15Boundary.PhysicalDetection
import Unified.L15Boundary.SeedTransfer

/-! Select the regularized readers by the ordinary existence theorem.
The choice does not depend on the label or the sign. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
universe w
variable {q H a β K A D α γ b c C c₂ C₂ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {μ : State}

variable {ξ R k : ℝ}

def RawRun (z : Stage.{u,w} q H a β K A D hq hk) (μ : State)
    (α γ ξ R k b c C c₂ C₂ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = α ∧ ∃ (X : Paths.Process z.Ω) (x : Paths.Field z.Ω),
    (α = 2 ∧ ∃ (reg : Fixed 2) (W : WhiteNoise z.P z.F)
        (_ : Room reg ξ R),
      WhitePath W reg.scheme γ μ X x ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnWalsh ((z.d s i).label D hq hk z.hh me) W) ∧
      ∀ i, ∃ θ η δ, SourceLabel (z.d true i) (z.d false i) μ X
        (futureWhite W) (WhiteLaw.{0} reg.regular γ) reg θ η δ ξ R k b c C c₂ C₂) ∨
    (∃ (j : Stable.Index) (_ : α = j.val) (reg : Fixed j.val)
        (J : Stable.MarkedPRM j z.P z.F)
        (_ : Room reg ξ R),
      MarkedPath J reg.scheme γ μ X x ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnStable ((z.d s i).label D hq hk z.hh me) J) ∧
      ∀ i, ∃ θ η δ, SourceLabel (z.d true i) (z.d false i) μ X
        (futureArray J) (MarkedLaw.{0} (α := j) reg.regular γ) reg θ η δ ξ R k b c C c₂ C₂)

set_option maxHeartbeats 2600000 in
theorem RawRun.run {z : Stage.{u,w} q H a β K A D hq hk}
    (data : RawRun z μ α γ ξ R k b c C c₂ C₂)
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1) (hb : 0 < b) :
    Run z μ α γ b c C c₂ C₂ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  have ad : Unified.Local16.RootAux.Admissible α γ := ⟨hα.1,hα.2,hγ.1,hγ.2⟩
  have time : ∀ i, (z.d false i).t = (z.d true i).t :=
    fun i => NNReal.eq ((z.time false i).trans (z.time true i).symm)
  have centre : ∀ i, (z.d false i).x = (z.d true i).x :=
    fun i => (z.centre false i).trans (z.centre true i).symm
  obtain ⟨idx,X,x,branches⟩ := data
  refine ⟨idx,X,x,?_⟩
  rcases branches with ⟨e,reg,W,room,path,tests,labels⟩ |
    ⟨j,e,reg,J,room,path,tests,labels⟩
  · have g : Unified.Local16.RootAux.Admissible 2 γ := e ▸ ad
    obtain ⟨ρ,pr,L,mark,f,family,_⟩ := white_family.{u} reg g
    refine Or.inl ⟨e,reg,W,ρ,pr,L,mark,f,path,family,tests,?_⟩
    intro i
    obtain ⟨θ,η,δ,s⟩ := labels i
    exact ⟨θ,η,δ,s.use hb z.hh (time i) (centre i) room family⟩
  · have g : Unified.Local16.RootAux.Admissible j.val γ := e ▸ ad
    obtain ⟨ρ,pr,L,mark,f,family,_⟩ := marked_family.{u} j reg g
    refine Or.inr ⟨j,e,reg,J,ρ,pr,L,mark,f,path,family,tests,?_⟩
    intro i
    obtain ⟨θ,η,δ,s⟩ := labels i
    exact ⟨θ,η,δ,s.use hb z.hh (time i) (centre i) room family⟩

set_option maxHeartbeats 3000000 in
theorem detection_with_starts {ι : Type v}
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (power : k = (3-α)/(2*(α-α*γ))) (scale : a = k + 1/2)
    (hH : a < H) (gap : q * H < β)
    (z : ι → Stage.{u,w} q H a β K A D hq hk)
    (ξ₀ R₀ : ℝ → ℝ) {c₀ s : ℝ}
    (hb : 0 < b) (hc : 0 < c₀) (hC : 0 < C) (h₂ : 0 < c₂) (hC₂ : 0 < C₂) (hs : 0 < s)
    (data : ∀ i, (z i).h < s →
      RawRun (z i) μ α γ (ξ₀ (z i).h) (R₀ (z i).h) k b (c₀/2) C c₂ C₂) :
    0 < c₀/2 ∧ 0 < C ∧ 0 < c₂ ∧ 0 < C₂ ∧
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ i, (z i).h ≤ δ →
        (z i).transfer (c₀/2) C c₂ C₂ ∧ (z i).both (c₀/2) C L := by
  have law : a = (3-α)/(2*(α-α*γ)) + 1/2 := by rw [scale,power]
  exact detection_physical (μ := μ) (b := b) hα hγ law hH gap z hc hC h₂ hC₂ hs
    (fun i hi => (data i hi).run hα hγ hb)

end SHEUnified.PairFive.Restart
