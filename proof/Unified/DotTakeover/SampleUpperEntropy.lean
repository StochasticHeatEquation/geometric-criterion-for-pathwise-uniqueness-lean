import Unified.DotTakeover.SampleUpperSequence
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingUnit_pos sampling_ratio_data)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1000000

/-- Original V20 low entropy directly on the same actual normalized
likelihood. The only interface is the original mass-change eligibility
for a.e. stopping level. No separately assumed oscillation bound. -/
theorem actual_low_entropy_grid
    {α γ : ℝ} {Ωn : ℕ→Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ→FM} {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ→Strong.Fixed α} {dn kn : ℕ→ℝ}
    (ha : 1<α) (hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hk : Tendsto kn atTop atTop) {G : ℝ} (hG0 : 0<G)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 α l)
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b : ℝ) :
    ∃ CO : ℝ, 0≤CO ∧ ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, let g := PaperGrid.mk 0 i D0 b
      DotBias6.oscAverage (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) (ratio (Xn n) (Yn n) (dn n))
        (-(meshSize i:ℝ)+2*(g.q:ℝ)) (2*tau g.q) ≤ ENNReal.ofReal (CO*(1+G)*2*tau g.q+e n) := by
  let CO := DotBias6.lowConstant α
  have hprice := DotBias6.price_pos (show 0<Real.log 2/2 by positivity)
  have hCO : 0≤CO := by unfold CO DotBias6.lowConstant; positivity
  let e := fun n => DotBias6.remainder G (kn n)/4
  have he : ∀ n, 0≤e n := by
    intro n
    unfold e DotBias6.remainder
    split
    · rename_i h; have : 0<kn n := by linarith
      positivity
    · norm_num
  have he0 : Tendsto e atTop (𝓝 0) := by simpa [e] using (DotBias6.remainder_tendsto hk G).div_const 4
  refine ⟨CO,hCO,Eventually.of_forall ?_⟩
  intro i
  refine ⟨e,he,he0,Eventually.of_forall ?_⟩
  intro n g
  obtain ⟨hm,hn,hc,h0⟩ := sampling_ratio_data (hX n) (hY n) (ho n) (hd n) (hdeq n)
  obtain ⟨θ,hs,ht,hprob,htv,hmono,hbound,hent,hOsc⟩ :=
    DotBias6.low_entropy hm hn hc h0 ha hG0 (hG n) (hEligible n)
  have hu : 0<(g.q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos i hD0)
  have huτ := tau_le_u hu.le
  have h4 := paper_four_q g hD0
  have hh : (meshSize g.i:ℝ)=(meshSize i:ℝ) := rfl
  have hcv : ∀ t ∈ Icc (5/4:ℝ) (3/2), t+(-(meshSize i:ℝ)+2*(g.q:ℝ))+2*tau g.q≤(2:ℝ) := by
    intro t ht
    linarith [ht.2]
  have h := hOsc (2*tau g.q) (-(meshSize i:ℝ)+2*(g.q:ℝ)) (mul_nonneg (by norm_num) (tau_pos hu).le) hcv
  simpa only [CO,e,mul_assoc] using h

theorem sample_upper_from_actual_low_entropy {α γ : ℝ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ} {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ → Strong.Fixed α} {dn kn : ℕ → ℝ}
    (ha : 1<α ∧ α≤2) (hg : 1/α≤γ ∧ γ<1)
    (hex : HitLimit27.Exhausts Bn)
    (hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (hord : ∀ n, (νn n).toMeasure ≤ (μn n).toMeasure)
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ) ≤ (Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop)
    {G : ℝ} (hG0 : 0<G)
    (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (K : ℕ → ℝ≥0 → Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (Ln n) (Bn n) γ (K n))
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b σ ρ H0 c0 C0 C1 R Cshort CE : ℝ)
    (hb : 0<b) (hσ : 0<σ) (hσρ : σ<ρ) (hρ : ρ<1/2)
    (hp1 : 0<b/massPower α γ-massPower α γ-1+σ)
    (hp2 : 0<1/2-b*(1-1/massPower α γ))
    (hH0 : 32≤H0) (hC1 : 0<C1) (hR : 8≤R) (hCshort : 0≤Cshort)
    (hCE : 0≤CE)
    (hShort1 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let g := PaperGrid.mk 0 i D0 b
      ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
        Unified.Hit27.ShortError (K n ((j:ℝ≥0)*g.Δ (massPower α γ))) (innerTest x R g.q b)
          ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) Cshort (e n))
    (hShort2 : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧
      Tendsto (fun n => e n/dn n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ t : ℝ≥0, 5/4≤t → t≤3/2 → ∀ x : ℝ, |x|≤2 →
      let gp := PaperGrid.mk t i D0 b
      ∀ j : Fin (gp.J (massPower α γ)),
        Unified.Hit27.ShortError (K n (gp.T-gp.v (massPower α γ) j))
          (Unified.Hit27.test x R gp.q b) ((gp.T-gp.v (massPower α γ) j:ℝ≥0):ℝ)
          (massPower α γ) Cshort (e n))
    (hEarly : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadEarly (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) (Yn n) g α γ H0 c0 C0) ≤
        CE*(1+G)*(g.q:ℝ)^σ+e n)
    (hEligible : ∀ n, ∀ᵐ l : ℝ ∂volume, 0<l →
      DotBias6.Eligible (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (ratio (Xn n) (Yn n) (dn n)) 2 α l) :
    Tendsto (fun i => limsup (fun n =>
      let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadSum (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (Xn n) (Yn n) g α γ H0 c0 C0 C1 R) / ((g.J (massPower α γ):ℝ)*(g.q:ℝ)^b)) atTop) atTop (𝓝 0) := by
  obtain ⟨CO,hCO,hOsc⟩ := actual_low_entropy_grid ha.1 hX hY ho hd hdeq hk hG0 hG hEligible D0 hD0 b
  exact sample_upper_original_conditional ha hg hex hX hY hord ho hd hdeq hd0 hk hG0 hG K hK D0 hD0 b σ ρ H0 c0 C0 C1 R Cshort CE CO
    hb hσ hσρ hρ hp1 hp2 hH0 hC1 hR hCshort hCE hCO hShort1 hShort2 hEarly hOsc

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.actual_low_entropy_grid
#print axioms Unified.DotTakeover.SampleUpper.sample_upper_from_actual_low_entropy

