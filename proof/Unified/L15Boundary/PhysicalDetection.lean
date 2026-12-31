import Unified.L15Boundary.TwoRestarts

/-! Specialize using one original regularized driver and one ordinary
solution per stage. The driver is shared by the killed stochastic
integrals for every label and both signs. -/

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

def Run (z : Stage.{u,w} q H a β K A D hq hk) (μ : State)
    (α γ b c C c₂ C₂ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = α ∧ ∃ (X : Paths.Process z.Ω) (x : Paths.Field z.Ω),
    (α = 2 ∧ ∃ (reg : Fixed 2) (W : WhiteNoise z.P z.F)
        (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ) (L : Laws WhiteData)
        (_ : IsMarkovKernel L) (f : Reader WhiteData),
      WhitePath W reg.scheme γ μ X x ∧
      RepresentsFamily (WhiteLaw.{0} reg.regular γ) ρ L f ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnWalsh ((z.d s i).label D hq hk z.hh me) W) ∧
      ∀ i, ∃ θ η δ, AtLabel (z.d true i) (z.d false i) μ X
        (futureWhite W) ρ f θ η δ b c C c₂ C₂) ∨
    (∃ (j : Stable.Index) (_ : α = j.val) (reg : Fixed j.val)
        (J : Stable.MarkedPRM j z.P z.F)
        (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ) (L : Laws MarkedData)
        (_ : IsMarkovKernel L) (f : Reader MarkedData),
      MarkedPath J reg.scheme γ μ X x ∧
      RepresentsFamily (MarkedLaw.{0} (α := j) reg.regular γ) ρ L f ∧
      (∀ s i (me : MeasurableSet ((z.d s i).success c C)),
        FarPair.OnStable ((z.d s i).label D hq hk z.hh me) J) ∧
      ∀ i, ∃ θ η δ, AtLabel (z.d true i) (z.d false i) μ X
        (futureArray J) ρ f θ η δ b c C c₂ C₂)

set_option maxHeartbeats 2400000 in
theorem Run.inputs {z : Stage.{u,w} q H a β K A D hq hk}
    (run : Run z μ α γ b c C c₂ C₂) : AllLabels z μ b c C c₂ C₂ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨_,X,x,branches⟩ := run
  rcases branches with ⟨_,reg,W,ρ,pr,L,mark,f,path,family,_,tests⟩ |
    ⟨j,_,reg,J,ρ,pr,L,mark,f,path,family,_,tests⟩
  · exact ⟨X,WhiteData,inferInstance,inferInstance,futureWhite W,ρ,pr,L,f,
      WhiteLaw.{0} reg.regular γ,family,white_physical (b := reg) path family,tests⟩
  · exact ⟨X,MarkedData,inferInstance,inferInstance,futureArray J,ρ,pr,L,f,
      MarkedLaw.{0} (α := j) reg.regular γ,family,marked_physical (b := reg) path family,tests⟩

set_option maxHeartbeats 2600000 in
/-- The original scale exponent, a single admissible pair α,γ, the
same fixed start and one choice of all constants for all permitted
coefficients. The local transfer rules are in AtLabel. -/
theorem detection_physical {ι : Type v}
    (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (scale : a = (3-α)/(2*(α-α*γ)) + 1/2)
    (hH : a < H) (gap : q * H < β)
    (z : ι → Stage.{u,w} q H a β K A D hq hk) {c₀ s : ℝ}
    (hc : 0 < c₀) (hC : 0 < C) (h₂ : 0 < c₂) (hC₂ : 0 < C₂) (hs : 0 < s)
    (data : ∀ i, (z i).h < s → Run (z i) μ α γ b (c₀/2) C c₂ C₂) :
    0 < c₀/2 ∧ 0 < C ∧ 0 < c₂ ∧ 0 < C₂ ∧
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ i, (z i).h ≤ δ →
        (z i).transfer (c₀/2) C c₂ C₂ ∧ (z i).both (c₀/2) C L := by
  have top : 0 < 3-α := by linarith [hα.2]
  have bot : 0 < α-α*γ :=
    sub_pos.mpr (mul_lt_of_lt_one_right (zero_lt_one.trans hα.1) hγ.2)
  have ha : 0 < a := by
    rw [scale]
    positivity
  exact detection_restart (μ := μ) (b := b) ha hH gap z hc hC h₂ hC₂ hs
    (fun i hi => (data i hi).inputs)

end SHEUnified.PairFive.Restart
