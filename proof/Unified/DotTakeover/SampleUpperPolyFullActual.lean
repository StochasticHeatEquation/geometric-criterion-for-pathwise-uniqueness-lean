import Unified.DotTakeover.SampleUpperFullActual
import Unified.DotTakeover.EarlyWindowPolyGrid
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpperPoly
open Unified.DotTakeover.SampleUpper
universe u
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.EarlyWindowPoly (white_actual_early_grid marked_actual_early_grid)
open Unified.DotTakeover.EarlyWindow (actualTerminalProb)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingUnit_pos sampling_ratio_data)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1000000

theorem white_sample_upper_from_original_inputs {γ : ℝ}
    {Ωn : ℕ → Type u} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ} 
    {Bn : ℕ → Strong.Fixed 2} {dn kn : ℕ → ℝ}
    {Wn : ∀ n, WhiteNoise (Pn n) (Fn n)}
    (ha : (1:ℝ)<2 ∧ (2:ℝ)≤2) (hg : 1/2≤γ ∧ γ<1)
    (hex : HitLimit27.Exhausts Bn)
    (hX : ∀ n, SchemePath (ClockRoot.Driver.white (Wn n)) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (ClockRoot.Driver.white (Wn n)) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (hord : ∀ n, (νn n).toMeasure ≤ (μn n).toMeasure)
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop)
    {G : ℝ} (hG0 : 0<G)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (K : ℕ → ℝ≥0 → Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.white (Wn n)) (Bn n) γ (K n))
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b σ ρ H0 c0 C0 C1 R Cshort COrd : ℝ)
    (hb : 0<b) (hσ : 0<σ) (hσρ : σ<ρ) (hρ : ρ<1/2)
    (hp1 : 0<b/massPower 2 γ-massPower 2 γ-1+σ)
    (hp2 : 0<1/2-b*(1-1/massPower 2 γ))
    (hH0 : 32≤H0) (hC1 : 0<C1) (hR : 8≤R) (hCshort : 0≤Cshort)
    (hc0 : 0<c0) (hC0 : 0<C0) (hCOrd : 0≤COrd)
    (hShort1 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let g := PaperGrid.mk 0 i D0 b
      ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower 2 γ) →
        Unified.Hit27.ShortError (K n ((j:ℝ≥0)*g.Δ (massPower 2 γ))) (innerTest x R g.q b)
          ((j:ℝ)*(g.Δ (massPower 2 γ):ℝ)) (massPower 2 γ) Cshort (e n))
    (hShort2 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ t : ℝ≥0, 5/4≤t → t≤3/2 → ∀ x : ℝ, |x|≤2 →
      let gp := PaperGrid.mk t i D0 b
      ∀ j : Fin (gp.J (massPower 2 γ)),
        Unified.Hit27.ShortError (K n (gp.T-gp.v (massPower 2 γ) j))
          (Unified.Hit27.test x R gp.q b) ((gp.T-gp.v (massPower 2 γ) j:ℝ≥0):ℝ)
          (massPower 2 γ) Cshort (e n))
    (hOrd : ∀ᶠ i : ℕ in atTop, let g := PaperGrid.mk 0 i D0 b
      ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM,
          ordinaryRealAverage g.q (Unified.Local16.Window05.k 2 γ) (c0*heatKernel 1 1)
            (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1)) (actualTerminalProb (K n) (hK n) v μ)) atTop ≤
          COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 2 l) :
    Tendsto (fun i => limsup (fun n =>
      let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadSum (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (Xn n) (Yn n) g 2 γ H0 c0 C0 C1 R) / ((g.J (massPower 2 γ):ℝ)*(g.q:ℝ)^b)) atTop) atTop (𝓝 0) := by
  let adm : RootAux.Admissible 2 γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨CE,hCE,hEarly⟩ := white_actual_early_grid adm hσ (by linarith) hCOrd hG0 (by linarith) hc0 hC0
    hX hY ho hd hdeq hk hG hEligible K hK D0 hD0 b hOrd
  exact sample_upper_from_actual_low_entropy ha hg hex hX hY hord ho hd hdeq hd0 hk hG0 hG K hK D0 hD0 b σ ρ H0 c0 C0 C1 R Cshort CE
    hb hσ hσρ hρ hp1 hp2 hH0 hC1 hR hCshort hCE hShort1 hShort2 hEarly hEligible

theorem marked_sample_upper_from_original_inputs (δ : Stable.Index) {γ : ℝ}
    {Ωn : ℕ → Type u} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ} 
    {Bn : ℕ → Strong.Fixed δ.val} {dn kn : ℕ → ℝ}
    {Dn : ∀ n, Stable.MarkedPRM δ (Pn n) (Fn n)}
    (ha : 1<δ.val ∧ δ.val≤2) (hg : 1/δ.val≤γ ∧ γ<1)
    (hex : HitLimit27.Exhausts Bn)
    (hX : ∀ n, SchemePath (ClockRoot.Driver.marked (Dn n)) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (ClockRoot.Driver.marked (Dn n)) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (hord : ∀ n, (νn n).toMeasure ≤ (μn n).toMeasure)
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop)
    {G : ℝ} (hG0 : 0<G)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (K : ℕ → ℝ≥0 → Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.marked (Dn n)) (Bn n) γ (K n))
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b σ ρ H0 c0 C0 C1 R Cshort COrd : ℝ)
    (hb : 0<b) (hσ : 0<σ) (hσρ : σ<ρ) (hρ : ρ<1/2)
    (hp1 : 0<b/massPower δ.val γ-massPower δ.val γ-1+σ)
    (hp2 : 0<1/2-b*(1-1/massPower δ.val γ))
    (hH0 : 32≤H0) (hC1 : 0<C1) (hR : 8≤R) (hCshort : 0≤Cshort)
    (hc0 : 0<c0) (hC0 : 0<C0) (hCOrd : 0≤COrd)
    (hShort1 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let g := PaperGrid.mk 0 i D0 b
      ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower δ.val γ) →
        Unified.Hit27.ShortError (K n ((j:ℝ≥0)*g.Δ (massPower δ.val γ))) (innerTest x R g.q b)
          ((j:ℝ)*(g.Δ (massPower δ.val γ):ℝ)) (massPower δ.val γ) Cshort (e n))
    (hShort2 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ t : ℝ≥0, 5/4≤t → t≤3/2 → ∀ x : ℝ, |x|≤2 →
      let gp := PaperGrid.mk t i D0 b
      ∀ j : Fin (gp.J (massPower δ.val γ)),
        Unified.Hit27.ShortError (K n (gp.T-gp.v (massPower δ.val γ) j))
          (Unified.Hit27.test x R gp.q b) ((gp.T-gp.v (massPower δ.val γ) j:ℝ≥0):ℝ)
          (massPower δ.val γ) Cshort (e n))
    (hOrd : ∀ᶠ i : ℕ in atTop, let g := PaperGrid.mk 0 i D0 b
      ∀ v : ℝ≥0, (g.q:ℝ)≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM,
          ordinaryRealAverage g.q (Unified.Local16.Window05.k δ.val γ) (c0*heatKernel 1 1)
            (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1)) (actualTerminalProb (K n) (hK n) v μ)) atTop ≤
          COrd*((g.q:ℝ)/((g.q:ℝ)+(v:ℝ)))^σ)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 δ.val l) :
    Tendsto (fun i => limsup (fun n =>
      let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadSum (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (Xn n) (Yn n) g δ.val γ H0 c0 C0 C1 R) / ((g.J (massPower δ.val γ):ℝ)*(g.q:ℝ)^b)) atTop) atTop (𝓝 0) := by
  let adm : RootAux.Admissible δ.val γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨CE,hCE,hEarly⟩ := marked_actual_early_grid δ adm hσ (by linarith) hCOrd hG0 (by linarith) hc0 hC0
    hX hY ho hd hdeq hk hG hEligible K hK D0 hD0 b hOrd
  exact sample_upper_from_actual_low_entropy ha hg hex hX hY hord ho hd hdeq hd0 hk hG0 hG K hK D0 hD0 b σ ρ H0 c0 C0 C1 R Cshort CE
    hb hσ hσρ hρ hp1 hp2 hH0 hC1 hR hCshort hCE hShort1 hShort2 hEarly hEligible

end Unified.DotTakeover.SampleUpperPoly
#print axioms Unified.DotTakeover.SampleUpperPoly.white_sample_upper_from_original_inputs
#print axioms Unified.DotTakeover.SampleUpperPoly.marked_sample_upper_from_original_inputs

