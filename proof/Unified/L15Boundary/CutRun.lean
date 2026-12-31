import Unified.L15Boundary.CutResult

/-! Retain the actual original trajectory and edit in the output. -/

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
variable {q H a β K A D α γ b c C c₂ p₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {μ : State}

variable {ξ R k : ℝ}

def CutRun (z : Stage.{u,w} q H a β K A D hq hk) (μ : State)
    (X : Paths.Process z.Ω) (θ : labels z.h → z.Ω → z.Ω)
    (α γ ξ R k b c C c₂ p₀ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = α ∧ ∃ x : Paths.Field z.Ω,
    (α = 2 ∧ ∃ (reg : Fixed 2) (W : WhiteNoise z.P z.F)
        (_ : Room reg ξ R),
      WhitePath W reg.scheme γ μ X x ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnWalsh ((z.d s i).label D hq hk z.hh me) W) ∧
      ∀ i, ∃ η δ, CutSource (z.d true i) (z.d false i) μ X
        (futureWhite W) (WhiteLaw.{0} reg.regular γ) reg (θ i) η δ ξ R k b c C c₂ p₀) ∨
    (∃ (j : Stable.Index) (_ : α = j.val) (reg : Fixed j.val)
        (J : Stable.MarkedPRM j z.P z.F)
        (_ : Room reg ξ R),
      MarkedPath J reg.scheme γ μ X x ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnStable ((z.d s i).label D hq hk z.hh me) J) ∧
      ∀ i, ∃ η δ, CutSource (z.d true i) (z.d false i) μ X
        (futureArray J) (MarkedLaw.{0} (α := j) reg.regular γ) reg (θ i) η δ ξ R k b c C c₂ p₀)

def ReadCuts (z : Stage.{u,w} q H a β K A D hq hk) (X : Paths.Process z.Ω)
    (θ : labels z.h → z.Ω → z.Ω) (c C U V : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  ∀ i, CutResult (z.d true i) (z.d false i) X (θ i) c C U V

set_option maxHeartbeats 3000000 in
theorem CutRun.read {z : Stage.{u,w} q H a β K A D hq hk}
    {X : Paths.Process z.Ω} {θ : labels z.h → z.Ω → z.Ω}
    (data : CutRun z μ X θ α γ ξ R k b c C c₂ p₀)
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) (hc₂ : 0 < c₂) (hp : 0 < p₀) :
    ReadCuts z X θ c C (terminalCost c H * A) (c₂*b*p₀) := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  have ad : Unified.Local16.RootAux.Admissible α γ := ⟨hα.1,hα.2,hγ.1,hγ.2⟩
  have time : ∀ i, (z.d false i).t = (z.d true i).t :=
    fun i => NNReal.eq ((z.time false i).trans (z.time true i).symm)
  obtain ⟨_,x,branches⟩ := data
  rcases branches with ⟨e,reg,W,room,path,_,rows⟩ | ⟨j,e,reg,J,room,path,_,rows⟩
  · have g : Unified.Local16.RootAux.Admissible 2 γ := e ▸ ad
    obtain ⟨ρ,pr,L,mark,f,family,law⟩ := white_family.{u} reg g
    intro i
    obtain ⟨η,δ,s⟩ := rows i
    exact s.result (time i) hb hc hH z.hh hc₂ hp room family (law path (z.d true i).t)
  · have g : Unified.Local16.RootAux.Admissible j.val γ := e ▸ ad
    obtain ⟨ρ,pr,L,mark,f,family,law⟩ := marked_family.{u} j reg g
    intro i
    obtain ⟨η,δ,s⟩ := rows i
    exact s.result (time i) hb hc hH z.hh hc₂ hp room family (law path (z.d true i).t)

theorem ReadCuts.meas {z : Stage.{u,w} q H a β K A D hq hk}
    {X : Paths.Process z.Ω} {θ : labels z.h → z.Ω → z.Ω} {U V : ℝ}
    (reads : ReadCuts z X θ c C U V) :
    letI := z.m
    letI := z.pr
    ∀ s i, MeasurableSet ((z.d s i).success c C) := by
  letI := z.m
  letI := z.pr
  intro s i
  cases s with
  | false => exact (reads i).second
  | true => exact (reads i).first

theorem CutRun.driver {z : Stage.{u,w} q H a β K A D hq hk}
    {X : Paths.Process z.Ω} {θ : labels z.h → z.Ω → z.Ω}
    (data : CutRun z μ X θ α γ ξ R k b c C c₂ p₀) :
    letI := z.m
    letI := z.pr
    letI := z.fc
    letI := z.rc
    ∀ s (me : ∀ i, MeasurableSet ((z.d s i).success c C)),
      OneDriver (fun i => (z.d s i).label D hq hk z.hh (me i)) z.α := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,x,branches⟩ := data
  intro s me
  rcases branches with ⟨e,reg,W,room,path,tests,_⟩ | ⟨j,e,reg,J,room,path,tests,_⟩
  · exact Or.inl ⟨idx.trans e,W,fun i => tests s i (me i)⟩
  · exact Or.inr ⟨j,(idx.trans e).symm,J,fun i => tests s i (me i)⟩

end SHEUnified.PairFive.Restart
