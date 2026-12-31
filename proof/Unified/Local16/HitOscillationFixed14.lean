import Unified.Local16.HitOscillationL27Sequence14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Window05
open G23.JointLaw (Regular WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Unified.Local16.Strong.cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {α γ d : ℝ}

/-- Only the genuine original short-Laplace interface remains. -/
def FixedShortGrid (D : ClockRoot.Driver P F α) (b : Local16.Strong.Fixed α)
    (γ : ℝ) (g : PaperGrid) (x R C err : ℝ) : Prop := by
  cases D with
  | white W =>
    exact ShortLaplaceGrid (WhiteLaw.{0} b.regular γ) (g.v (massPower 2 γ))
      g.T (outerBall x R g.q) (g.η^2) C err (massPower 2 γ)
  | @marked a W =>
    exact ShortLaplaceGrid (MarkedLaw.{0} (α:=a) b.regular γ)
      (g.v (massPower a.val γ)) g.T (outerBall x R g.q) (g.η^2) C err (massPower a.val γ)

variable {L : ClockRoot.Driver P F α} {B : Local16.Strong.Fixed α}

theorem hit_oscillation_fixed_short_conditional (hg : RootAux.Admissible α γ)
    (hX : SchemePath L B.scheme γ μ X u) (hY : SchemePath L B.scheme γ ν Y w)
    (hord : ν.toMeasure ≤ μ.toMeasure)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d)
    (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0)
    (hb : 0 < g.bStar) (hJ : 0 < g.J (massPower α γ))
    (x R H0 c0 C0 C1 A C Ctail : ℝ) (hx : |x| ≤ 2) (hR : 8 ≤ R)
    (hC : 0 ≤ C) (hCtail : 0 ≤ Ctail) (hA : 4*(Real.exp 1*C+2*Ctail) ≤ A)
    (CM M tailErr err : ℝ) (hCM : 0 ≤ CM) (hM : 0 < M)
    (htErr : 0 ≤ tailErr) (herr : 0 ≤ err)
    (hShort : FixedShortGrid L B γ g x R C err)
    (hTail : let v := g.v (massPower α γ)
      let H := g.H α γ X Y x R H0 c0 C0 C1 A
      ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) g.η →
        P (S ∩ (low X g.T (outerBall x R g.q) (g.η^2))ᶜ) ≤
          ENNReal.ofReal (Ctail*g.η*(g.τ:ℝ)^(-massPower α γ)+CM*(g.q:ℝ)^M+tailErr) * P S) :
    let Q := Bias.law P (ratio X Y d) 2
    let H := g.H α γ X Y x R H0 c0 C0 C1 A
    (∫⁻ ω, hitWeight H (sampleW X Y (g.v (massPower α γ)) x R g.q) ω ∂Q) ≤
      4*(∫⁻ ω in oscLog (ratio X Y d) (g.s1+g.q) g.T,
          normalized X Y g.T (testOne (outerBall x R g.q)) ω ∂Q) +
        ENNReal.ofReal (8*CM*(g.q:ℝ)^M+8*tailErr+4*(Real.exp 1*g.η^2*(err/d))+
          4*badMassError P X Y d g.η) := by
  cases L with
  | white W =>
    exact hit_oscillation_white_short_conditional W (b:=B.regular) hg hX hY hord ho hd hdeq g ht ht' hD0 hb hJ
      x R H0 c0 C0 C1 A C Ctail hx hR hC hCtail hA CM M tailErr err hCM hM htErr herr hShort hTail
  | marked W =>
    exact hit_oscillation_marked_short_conditional W (b:=B.regular) hg hX hY hord ho hd hdeq g ht ht' hD0 hb hJ
      x R H0 c0 C0 C1 A C Ctail hx hR hC hCtail hA CM M tailErr err hCM hM htErr herr hShort hTail

#print axioms hit_oscillation_fixed_short_conditional
end SHEG14.FirstHit
