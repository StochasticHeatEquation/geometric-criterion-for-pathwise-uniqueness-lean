import Unified.Local16.HitOscillationLow14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Window05
open G23.JointLaw (Regular WhiteLaw MarkedLaw Joint WhiteData MarkedData)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Unified.Local16.Strong.cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ d : ℝ}

/-- Actual original oscillation with the low-mass and maximal mass interfaces
eliminated. The original short-Laplace and hit-exceedance estimates themselves
are still explicit dependencies. -/
theorem hit_oscillation_white_short_conditional (W : WhiteNoise P F) {b : Regular 2}
    (hg : RootAux.Admissible 2 γ) (hX : WhitePath W b.val γ μ X u)
    (hY : WhitePath W b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d)
    (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0)
    (hb : 0 < g.bStar) (hJ : 0 < g.J (massPower 2 γ))
    (x R H0 c0 C0 C1 A C Ctail : ℝ) (hx : |x| ≤ 2) (hR : 8 ≤ R)
    (hC : 0 ≤ C) (hCtail : 0 ≤ Ctail) (hA : 4*(Real.exp 1*C+2*Ctail) ≤ A)
    (CM M tailErr err : ℝ) (hCM : 0 ≤ CM) (hM : 0 < M)
    (htErr : 0 ≤ tailErr) (herr : 0 ≤ err)
    (hShort : ShortLaplaceGrid (WhiteLaw.{0} b γ) (g.v (massPower 2 γ)) g.T
      (outerBall x R g.q) (g.η^2) C err (massPower 2 γ))
    (hTail : let v := g.v (massPower 2 γ)
      let H := g.H 2 γ X Y x R H0 c0 C0 C1 A
      ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) g.η →
        P (S ∩ (low X g.T (outerBall x R g.q) (g.η^2))ᶜ) ≤
          ENNReal.ofReal (Ctail*g.η*(g.τ:ℝ)^(-massPower 2 γ)+CM*(g.q:ℝ)^M+tailErr) * P S) :
    let Q := Bias.law P (ratio X Y d) 2
    let H := g.H 2 γ X Y x R H0 c0 C0 C1 A
    (∫⁻ ω, hitWeight H (sampleW X Y (g.v (massPower 2 γ)) x R g.q) ω ∂Q) ≤
      4*(∫⁻ ω in oscLog (ratio X Y d) (g.s1+g.q) g.T,
          normalized X Y g.T (testOne (outerBall x R g.q)) ω ∂Q) +
        ENNReal.ofReal (8*CM*(g.q:ℝ)^M+8*tailErr+4*(Real.exp 1*g.η^2*(err/d))+
          4*badMassError P X Y d g.η) := by
  exact hit_oscillation_paper_grid_entropy_conditional (L:=.white W) (c:=b.val) hX hY
    ho hd hdeq g ht ht' hD0 hb hJ x R H0 c0 C0 C1 A (Real.exp 1*C) Ctail hx hR
    (by positivity) hCtail hA CM M tailErr (Real.exp 1*g.η^2*(err/d))
    hCM hM htErr (by positivity) (paperGrid_low_white W hg hX hY hord ho hd g ht ht' hD0
      x R H0 c0 C0 C1 A C err hC herr hShort) hTail

/-- Actual original oscillation with the low-mass and maximal mass interfaces
eliminated. The original short-Laplace and hit-exceedance estimates themselves
are still explicit dependencies. -/
theorem hit_oscillation_marked_short_conditional {a : Index} (W : MarkedPRM a P F) {b : Regular a.val}
    (hg : RootAux.Admissible a.val γ) (hX : MarkedPath W b.val γ μ X u)
    (hY : MarkedPath W b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d)
    (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0)
    (hb : 0 < g.bStar) (hJ : 0 < g.J (massPower a.val γ))
    (x R H0 c0 C0 C1 A C Ctail : ℝ) (hx : |x| ≤ 2) (hR : 8 ≤ R)
    (hC : 0 ≤ C) (hCtail : 0 ≤ Ctail) (hA : 4*(Real.exp 1*C+2*Ctail) ≤ A)
    (CM M tailErr err : ℝ) (hCM : 0 ≤ CM) (hM : 0 < M)
    (htErr : 0 ≤ tailErr) (herr : 0 ≤ err)
    (hShort : ShortLaplaceGrid (MarkedLaw.{0} (α:=a) b γ) (g.v (massPower a.val γ)) g.T
      (outerBall x R g.q) (g.η^2) C err (massPower a.val γ))
    (hTail : let v := g.v (massPower a.val γ)
      let H := g.H a.val γ X Y x R H0 c0 C0 C1 A
      ∀ i S, MeasurableSet[F (v i)] S → S ⊆ first H i ∩ goodMass X Y (v i) g.η →
        P (S ∩ (low X g.T (outerBall x R g.q) (g.η^2))ᶜ) ≤
          ENNReal.ofReal (Ctail*g.η*(g.τ:ℝ)^(-massPower a.val γ)+CM*(g.q:ℝ)^M+tailErr) * P S) :
    let Q := Bias.law P (ratio X Y d) 2
    let H := g.H a.val γ X Y x R H0 c0 C0 C1 A
    (∫⁻ ω, hitWeight H (sampleW X Y (g.v (massPower a.val γ)) x R g.q) ω ∂Q) ≤
      4*(∫⁻ ω in oscLog (ratio X Y d) (g.s1+g.q) g.T,
          normalized X Y g.T (testOne (outerBall x R g.q)) ω ∂Q) +
        ENNReal.ofReal (8*CM*(g.q:ℝ)^M+8*tailErr+4*(Real.exp 1*g.η^2*(err/d))+
          4*badMassError P X Y d g.η) := by
  exact hit_oscillation_paper_grid_entropy_conditional (L:=.marked W) (c:=b.val) hX hY
    ho hd hdeq g ht ht' hD0 hb hJ x R H0 c0 C0 C1 A (Real.exp 1*C) Ctail hx hR
    (by positivity) hCtail hA CM M tailErr (Real.exp 1*g.η^2*(err/d))
    hCM hM htErr (by positivity) (paperGrid_low_marked W hg hX hY hord ho hd g ht ht' hD0
      x R H0 c0 C0 C1 A C err hC herr hShort) hTail

#print axioms hit_oscillation_white_short_conditional
#print axioms hit_oscillation_marked_short_conditional
end SHEG14.FirstHit
