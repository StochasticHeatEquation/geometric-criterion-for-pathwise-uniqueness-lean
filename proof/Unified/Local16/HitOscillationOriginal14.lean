import Unified.Local16.HitOscillationActual14
import Unified.Local16.HitSamplingConvention14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

structure PaperGrid where
  t : ℝ≥0
  i : ℕ
  D0 : ℝ≥0
  bStar : ℝ

def PaperGrid.q (g : PaperGrid) := samplingUnit g.i g.D0
def PaperGrid.s1 (g : PaperGrid) := samplingS1 g.t g.i g.D0
def PaperGrid.τ (g : PaperGrid) := samplingTau g.q
def PaperGrid.η (g : PaperGrid) := samplingEta g.q g.bStar
def PaperGrid.Δ (g : PaperGrid) (a : ℝ) := samplingDelta g.q g.bStar a
def PaperGrid.J (g : PaperGrid) (a : ℝ) := samplingCount g.q g.bStar a
def PaperGrid.v (g : PaperGrid) (a : ℝ) := sampleGrid g.s1 g.q (g.Δ a) (g.J a)
def PaperGrid.T (g : PaperGrid) := sampleTerminal g.s1 g.q g.τ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {α γ : ℝ}
    {L : ClockRoot.Driver P F α} {c : SHEClosed.Conditional.Scheme α} {d : ℝ}

def PaperGrid.H (g : PaperGrid) (α γ : ℝ) (X Y : Paths.Process Ω)
    (x R H0 c0 C0 C1 A : ℝ) :=
  sampleH X Y g.s1 (g.v (massPower α γ)) x g.q R g.η g.τ (k α γ) (massPower α γ) H0 c0 C0 C1 A

/-- Original h=2^-i, u=h/D0, η=u^b*, τ=u/(1+|log u|)^2,
Δ=η^(1/a), J=floor(τ/Δ) sampling convention. All deterministic grid
constraints are consequences, not additional statistical premises. -/
theorem hit_oscillation_paper_grid_conditional (hX : SchemePath L c γ μ X u)
    (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d) (g : PaperGrid)
    (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0) (hb : 0 < g.bStar)
    (_hJ : 0 < g.J (massPower α γ))
    (x R H0 c0 C0 C1 A Clo Ctail : ℝ) (_hx : |x| ≤ 2)
    (hR : 8 ≤ R) (hClo : 0 ≤ Clo) (hCtail : 0 ≤ Ctail) (hA : 4*(Clo+2*Ctail) ≤ A)
    (CM M tailErr lowErr badErr : ℝ) (hCM : 0 ≤ CM) (hM : 0 < M)
    (htErr : 0 ≤ tailErr) (hlErr : 0 ≤ lowErr) (hbErr : 0 ≤ badErr)
    (hLow : let Q := Bias.law P (ratio X Y d) 2
      let H := g.H α γ X Y x R H0 c0 C0 C1 A
      let B := outerBall x R g.q
      (∫⁻ ω in hit H ∩ low X g.T B (g.η^2), normalized X Y g.T (testOne B) ω ∂Q) ≤
        ENNReal.ofReal (Clo*g.η^2*(g.τ:ℝ)^(-massPower α γ))*Q (hit H)+ENNReal.ofReal lowErr)
    (hBad : Bias.law P (ratio X Y d) 2 {ω | ∃ t ≤ 2, g.η < massDifference X Y ω t} ≤ ENNReal.ofReal badErr)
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
        ENNReal.ofReal (8*CM*(g.q:ℝ)^M+8*tailErr+4*lowErr+4*badErr) := by
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hq1 : g.q ≤ 1 := samplingUnit_le_one g.i hD0
  have hτ : 0 < g.τ := samplingTau_pos hq
  have hτq : g.τ ≤ g.q := samplingTau_le g.q
  have hη0 : 0 ≤ g.η := (samplingEta_pos hq g.bStar).le
  have hη1 : g.η ≤ 1 := samplingEta_le_one hq1 hb.le
  have hn : (g.J (massPower α γ):ℝ≥0)*g.Δ (massPower α γ) ≤ g.τ := samplingCount_mul_le hq g.bStar _
  have hT : g.T ≤ 2 := (samplingTerminal_le_time g.t g.i ht hD0).trans
    (ht'.trans (show (3/2:ℝ≥0) ≤ 2 by exact_mod_cast (show (3/2:ℝ) ≤ 2 by norm_num)))
  exact hit_oscillation_sampling_conditional hX hY ho hd hdeq g.s1 g.q g.τ (g.Δ (massPower α γ))
    (g.J (massPower α γ)) hn hq hτ hτq hT
    x R g.η H0 c0 C0 C1 A Clo Ctail hR hη0 hη1 hClo hCtail hA CM M tailErr lowErr badErr
    hCM hM htErr hlErr hbErr hLow hBad hTail

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.hit_oscillation_paper_grid_conditional
#check @SHEG14.FirstHit.hit_oscillation_paper_grid_conditional
