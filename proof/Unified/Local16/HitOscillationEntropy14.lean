import Unified.Local16.HitMaxMass14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {γ α : ℝ} {L : ClockRoot.Driver P F α} {c : SHEClosed.Conditional.Scheme α} {d : ℝ}

/-- Original paper hit-oscillation, with the maximal mass exception no
longer a premise. The error is the actual original Q-probability whose
vanishing along every low-entropy sequence is sampling_bad_mass_tendsto.
Only original upstream short-Laplace and hit-exceedance-tail remain. -/
theorem hit_oscillation_paper_grid_entropy_conditional (hX : SchemePath L c γ μ X u)
    (hY : SchemePath L c γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hdeq : (μ.mass:ℝ)-(ν.mass:ℝ)=d) (g : PaperGrid)
    (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0) (hb : 0 < g.bStar)
    (hJ : 0 < g.J (massPower α γ))
    (x R H0 c0 C0 C1 A Clo Ctail : ℝ) (hx : |x| ≤ 2)
    (hR : 8 ≤ R) (hClo : 0 ≤ Clo) (hCtail : 0 ≤ Ctail) (hA : 4*(Clo+2*Ctail) ≤ A)
    (CM M tailErr lowErr : ℝ) (hCM : 0 ≤ CM) (hM : 0 < M)
    (htErr : 0 ≤ tailErr) (hlErr : 0 ≤ lowErr)
    (hLow : let Q := Bias.law P (ratio X Y d) 2
      let H := g.H α γ X Y x R H0 c0 C0 C1 A
      let B := outerBall x R g.q
      (∫⁻ ω in hit H ∩ low X g.T B (g.η^2), normalized X Y g.T (testOne B) ω ∂Q) ≤
        ENNReal.ofReal (Clo*g.η^2*(g.τ:ℝ)^(-massPower α γ))*Q (hit H)+ENNReal.ofReal lowErr)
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
        ENNReal.ofReal (8*CM*(g.q:ℝ)^M+8*tailErr+4*lowErr+4*badMassError P X Y d g.η) := by
  exact hit_oscillation_paper_grid_conditional hX hY ho hd hdeq g ht ht' hD0 hb hJ
    x R H0 c0 C0 C1 A Clo Ctail hx hR hClo hCtail hA CM M tailErr lowErr
    (badMassError P X Y d g.η) hCM hM htErr hlErr (badMassError_nonneg g.η)
    hLow (badMassError_eq hX hY ho hd hdeq g.η).le hTail

theorem hit_oscillation_error_tendsto {lowErr tailErr badErr : ℕ → ℝ}
    (hl : Tendsto lowErr atTop (𝓝 0)) (ht : Tendsto tailErr atTop (𝓝 0))
    (hb : Tendsto badErr atTop (𝓝 0)) :
    Tendsto (fun n => 8*tailErr n+4*lowErr n+4*badErr n) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using ((ht.const_mul 8).add (hl.const_mul 4)).add (hb.const_mul 4)

#print axioms hit_oscillation_paper_grid_entropy_conditional
#print axioms hit_oscillation_error_tendsto
end SHEG14.FirstHit
