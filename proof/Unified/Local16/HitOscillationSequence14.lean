import Unified.Local16.HitOscillationFixed14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

/-- Original hit-oscillation theorem on the actual regularization sequence.
Both L28 all-time maximum mass and L27 high exceedance tails are proved
and directly imported. Constants are chosen before the physical grid.
The sole remaining named original input is the two-start short-Laplace
estimate with its specified o_n(m) additive error, uniform over each
fixed grid and bounded spatial shifts. -/
theorem hit_oscillation_sequence_short_conditional {α γ : ℝ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ} {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ → Local16.Strong.Fixed α} {dn kn : ℕ → ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hex : HitLimit27.Exhausts Bn)
    (hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (hord : ∀ n, (νn n).toMeasure ≤ (μn n).toMeasure)
    (ho : ∀ n, ∀ᵐ ω ∂Pn n, ∀ t, (Yn n t ω : Measure ℝ) ≤ (Xn n t ω : Measure ℝ))
    (hd : ∀ n, 0 < dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop) {G : ℝ}
    (hG : ∀ n, (∫ ω, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 ω))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) < G)
    (Cshort C1 bStar M : ℝ) (hCshort : 0 ≤ Cshort) (hC1 : 0 ≤ C1)
    (hb : 0 < bStar) (hM : 0 < M) :
    ∃ Ctail CM : ℝ, 0 ≤ Ctail ∧ 0 ≤ CM ∧
      ∀ (g : PaperGrid) (R : ℝ), g.bStar = bStar → 4 ≤ g.D0 →
        7 ≤ |Real.log (g.q:ℝ)| → 8 ≤ R → 0 < g.J (massPower α γ) →
      ∀ err : ℕ → ℝ, (∀ n, 0 ≤ err n) → Tendsto (fun n => err n/dn n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 →
        ∀ x : ℝ, |x| ≤ 2 → FixedShortGrid (Ln n) (Bn n) γ {g with t:=t} x R Cshort (err n)) →
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 → ∀ x : ℝ, |x| ≤ 2 →
        let gp : PaperGrid := {g with t:=t}
        ∀ H0 c0 C0 A : ℝ, 4*(Real.exp 1*Cshort+2*Ctail) ≤ A →
        let Q := Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2
        let H := gp.H α γ (Xn n) (Yn n) x R H0 c0 C0 C1 A
        (∫⁻ ω, hitWeight H (sampleW (Xn n) (Yn n) (gp.v (massPower α γ)) x R gp.q) ω ∂Q) ≤
          4*(∫⁻ ω in oscLog (ratio (Xn n) (Yn n) (dn n)) (gp.s1+gp.q) gp.T,
              normalized (Xn n) (Yn n) gp.T (testOne (outerBall x R gp.q)) ω ∂Q) +
            ENNReal.ofReal (8*CM*(gp.q:ℝ)^M+ε n) := by
  obtain ⟨C,hC,high⟩ := paperGrid_high_tail_sequence ha hg hex hX hY ho
  let Ctail := Unified.Hit27.leading C C1
  let CM := Unified.Hit27.remainder bStar (M+1) (C1+1)
  have hgap := Unified.Hit27.gap_pos
  have hCt : 0 ≤ Ctail := by unfold Ctail Unified.Hit27.leading; positivity
  have hCM : 0 ≤ CM := by unfold CM Unified.Hit27.remainder Unified.Hit27.outsideRate; positivity
  refine ⟨Ctail,CM,hCt,hCM,?_⟩
  intro g R hbEq hD0 hl hR hJ err herr hrel hshort
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hη : 0 < g.η := samplingEta_pos hq g.bStar
  obtain ⟨e,he,he0,hhigh⟩ := high g R hD0 hl hR (by rw [hbEq]; exact hb.le)
  let ε := fun n => 8*e n+4*(Real.exp 1*g.η^2*(err n/dn n))+
    4*badMassError (Pn n) (Xn n) (Yn n) (dn n) g.η
  have hb0 := sampling_bad_mass_tendsto hX hY ho hd hdeq hd0 hk hG hη
  have hlow0 := low_error_vanish hrel (g.η^2)
  have hε : ∀ n, 0 ≤ ε n := by
    intro n
    unfold ε
    have hn : 0 ≤ badMassError (Pn n) (Xn n) (Yn n) (dn n) g.η := measureReal_nonneg
    have hd1 := hd n
    have he1 := he n
    have her := herr n
    positivity
  refine ⟨ε,hε,hit_oscillation_error_tendsto hlow0 he0 hb0,?_⟩
  filter_upwards [hhigh,hshort] with n hn hsn
  intro t ht ht' x hx gp H0 c0 C0 A hA
  have hh := hn t x hx C1 hC1 M H0 c0 C0 A
  have htail : let v := gp.v (massPower α γ)
      let H := gp.H α γ (Xn n) (Yn n) x R H0 c0 C0 C1 A
      ∀ i S, MeasurableSet[Fn n (v i)] S →
        S ⊆ first H i ∩ goodMass (Xn n) (Yn n) (v i) gp.η →
        Pn n (S ∩ (low (Xn n) gp.T (outerBall x R gp.q) (gp.η^2))ᶜ) ≤
        ENNReal.ofReal (Ctail*gp.η*(gp.τ:ℝ)^(-massPower α γ)+CM*(gp.q:ℝ)^M+e n)*Pn n S := by
    simpa only [Ctail,CM,gp,hbEq] using hh
  have hout := hit_oscillation_fixed_short_conditional ⟨ha.1,ha.2,hg.1,hg.2⟩
    (hX n) (hY n) (hord n) (ho n) (hd n) (hdeq n) gp ht ht' hD0
    (by simpa only [gp,hbEq] using hb) (by exact hJ) x R H0 c0 C0 C1 A Cshort Ctail
    hx hR hCshort hCt hA CM M (e n) (err n) hCM hM (he n) (herr n) (hsn t ht ht' x hx) htail
  have hηeq : gp.η = g.η := rfl
  simpa only [ε,add_assoc,hηeq] using hout

#print axioms hit_oscillation_sequence_short_conditional
end SHEG14.FirstHit
