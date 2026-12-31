import Unified.DotTakeover.SampleUpperAssembly
import Unified.Local16.HitOscillationSequence14
import Unified.Local16.ShortLaplaceUniform14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingUnit_pos hitWeight sampleW oscLog testOne outerBall badMassError
  sampling_bad_mass_tendsto hit_oscillation_sequence_short_conditional fixed_short_grid_uniform_from_ordinary)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1800000

/-- Original sample-upper, with the two relative short-Laplace families and
the original early-window and low-entropy outputs at each fixed large grid.
The first-hit contribution, maximal mass, occupation, center integration,
strong Markov laws and all power/grid estimates are proved, not premises.
No exchange of the n-first and i-second limits is used. -/
theorem sample_upper_original_conditional {α γ : ℝ}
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
    (D0 : ℝ≥0) (hD0 : 4≤D0) (b σ ρ H0 c0 C0 C1 R Cshort CE CO : ℝ)
    (hb : 0<b) (hσ : 0<σ) (hσρ : σ<ρ) (hρ : ρ<1/2)
    (hp1 : 0<b/massPower α γ-massPower α γ-1+σ)
    (hp2 : 0<1/2-b*(1-1/massPower α γ))
    (hH0 : 32≤H0) (hC1 : 0<C1) (hR : 8≤R) (hCshort : 0≤Cshort)
    (hCE : 0≤CE) (hCO : 0≤CO)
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
    (hOsc : ∀ᶠ i : ℕ in atTop, ∃ e : ℕ→ℝ, (∀ n, 0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, let g := PaperGrid.mk 0 i D0 b
      DotBias6.oscAverage (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) (ratio (Xn n) (Yn n) (dn n))
        (-(meshSize i:ℝ)+2*(g.q:ℝ)) (2*tau g.q) ≤ ENNReal.ofReal (CO*(1+G)*2*tau g.q+e n)) :
    Tendsto (fun i => limsup (fun n =>
      let g := PaperGrid.mk 0 i D0 b
      bracket (paperReadSum (Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)
        (Xn n) (Yn n) g α γ H0 c0 C0 C1 R) / ((g.J (massPower α γ):ℝ)*(g.q:ℝ)^b)) atTop) atTop (𝓝 0) := by
  let a := massPower α γ
  let adm : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have ha1 : 1≤a := admissible_massPower_ge_one adm
  have hba : a<b := paper_bstar_gt_a ha1 (by linarith : σ<1) hp1
  let M := 3+b*(1-1/a)
  have ha0 : 0<a := by linarith
  have hM : 0<M := by
    have h : 1/a≤1 := (div_le_iff₀ ha0).mpr (by linarith)
    dsimp [M]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr h)]
  obtain ⟨Ctail,CM,hCt,hCM,hHitSeq⟩ :=
    hit_oscillation_sequence_short_conditional ha hg hex hX hY hord ho hd hdeq hd0 hk hG
      Cshort C1 b M hCshort hC1.le hb hM
  let A := 4*(Real.exp 1*Cshort+2*Ctail)
  have hA : 0≤A := by dsimp [A]; positivity
  let p := 1+Real.exp (C1+1)*Cshort
  have hp : 0≤p := by dsimp [p]; positivity
  let Ttail := Real.exp (C1+1)*tailConstant (admissible_massPower_ge_one adm) hb.le hM
  have hTtail : 0≤Ttail := mul_nonneg (Real.exp_pos _).le (tailConstant_bound (admissible_massPower_ge_one adm) hb.le hM).1
  let Cmain := p*(1+G)*(A*CE+12*R*CO)
  let Kerr := p*8*CM+2*Ttail
  have hR0 : 0≤R := by linarith
  have hCmain : 0≤Cmain := by dsimp [Cmain]; positivity
  have hKerr : 0≤Kerr := by dsimp [Kerr]; positivity
  let gs := fun i : ℕ => PaperGrid.mk 0 i D0 b
  let us := fun i => ((gs i).q:ℝ)
  let Js := fun i => (gs i).J a
  let Q := fun n => Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2
  let obsRead := fun i n => bracket (paperReadSum (Q n) (Xn n) (Yn n) (gs i) α γ H0 c0 C0 C1 R)
  have hu : Tendsto us atTop (𝓝 0) := samplingUnit_tendsto D0
  have hu0 : ∀ i, 0<us i := fun i => NNReal.coe_pos.mpr (samplingUnit_pos i hD0)
  have hgrid := paper_grid_exists hD0 ha1 hba
  have hgrid' : ∀ᶠ i in atTop, 0<Js i ∧ tau (us i)*((us i)^b)^(1-1/a)/2 ≤ (Js i:ℝ)*(us i)^b ∧
      1+Real.log (Js i:ℝ) ≤ (1+b/a)*bigL (us i) :=
    hgrid.mono fun i hi => ⟨hi.2.1,hi.2.2.2⟩
  have hL0 : 0≤1+b/a := by positivity
  change Tendsto (fun i => limsup (fun n => obsRead i n/((Js i:ℝ)*(us i)^b)) atTop) atTop (𝓝 0)
  apply sample_upper_double_limit_exists ha1 hb.le hCmain hKerr hL0 hp1 hp2 hu (Eventually.of_forall hu0)
    hgrid' obsRead (fun i n => paperReadSum_bracket_nonneg (Q n) (Xn n) (Yn n) (gs i) α γ H0 c0 C0 C1 R)
  filter_upwards [hgrid,hShort1,hShort2,hEarly,hOsc] with i hgi h1 h2 hE hO
  let g := gs i
  let u := us i
  let J := Js i
  let η := u^b
  let τ := tau u
  have hu' : 0<u := hu0 i
  have hη : 0<η := Real.rpow_pos_of_pos hu' _
  have hτ : 0<τ := tau_pos hu'
  have hJ : 0<J := hgi.2.1
  let l := 1+Real.log (J:ℝ)
  have hl : 1≤l := by
    have hj : 1≤(J:ℝ) := by exact_mod_cast hJ
    dsimp [l]
    linarith [Real.log_nonneg hj]
  have hl0 : 0≤l := by linarith
  obtain ⟨e1,he1,he10,hsh1⟩ := h1
  obtain ⟨e2,he2,he20,hsh2⟩ := h2
  obtain ⟨eE,heE,hEn⟩ := hE
  obtain ⟨eO,heO,heO0,hOn⟩ := hO
  have hFix := fixed_short_grid_uniform_from_ordinary adm K hK g R Cshort e2 hsh2
  obtain ⟨eHit,heHit,heHit0,hHit⟩ :=
    hHitSeq g R rfl hD0 hgi.2.2.1 hR hJ e2 he2 he20 hFix
  let ζ := fun n => badMassError (Pn n) (Xn n) (Yn n) (dn n) η
  have hζ0 : Tendsto ζ atTop (𝓝 0) := sampling_bad_mass_tendsto hX hY ho hd hdeq hd0 hk hG hη
  let S := A*η*τ^(-a)
  let Z := 4*(2*(3*R*Real.sqrt u/4))
  have hS : 0≤S := mul_nonneg (mul_nonneg hA hη.le) (Real.rpow_nonneg hτ.le _)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  let err := fun n => p*l*(S*eE n+Z*eO n+eHit n) +
    2*(J:ℝ)^2*(Real.exp (C1+1)*η*(e1 n/dn n)+ζ n)
  have he' : Tendsto err atTop (𝓝 0) := by
    have h1' : Tendsto (fun n => S*eE n+Z*eO n+eHit n) atTop (𝓝 0) := by
      simpa using ((heE.const_mul S).add (heO0.const_mul Z)).add heHit0
    have h2' : Tendsto (fun n => Real.exp (C1+1)*η*(e1 n/dn n)+ζ n) atTop (𝓝 0) := by
      simpa using (he10.const_mul (Real.exp (C1+1)*η)).add hζ0
    simpa [err] using (h1'.const_mul (p*l)).add (h2'.const_mul (2*(J:ℝ)^2))
  refine ⟨err,he',?_⟩
  filter_upwards [hsh1,hEn,hOn,hHit] with n hn1 hnE hnO hnHit
  let Ebr := bracket (paperReadEarly (Q n) (Yn n) g α γ H0 c0 C0)
  let errHit := 8*CM*u^M+eHit n
  let OB := CO*(1+G)*2*τ+eO n
  have heHitn : 0≤eHit n := heHit n
  have heOn : 0≤eO n := heO n
  have hErrHit : 0≤errHit := by dsimp [errHit]; positivity
  have hOB : 0≤OB := by dsimp [OB]; positivity
  have hf := fixed_ordinary_sample_bracket adm (hX n) (hY n) (ho n) (hd n) (hdeq n) (K n) (hK n)
      g hgi.1 hD0 hJ hb H0 c0 C0 C1 R A Cshort M (e1 n) errHit OB
      (by linarith) hC1.le hR hA hCshort hM (he1 n) hErrHit hOB hn1
      (fun t ht ht' x hx => hnHit t ht ht' x hx H0 c0 C0 A le_rfl) hnO
  have hEbr : Ebr ≤ CE*(1+G)*u^σ+eE n := hnE
  have hreplace : S*Ebr+Z*OB+errHit ≤ S*(CE*(1+G)*u^σ+eE n)+Z*OB+errHit :=
    by linarith only [mul_le_mul_of_nonneg_left hEbr hS]
  have hscaled := mul_le_mul_of_nonneg_left hreplace (mul_nonneg hp hl0)
  have hfixed : obsRead i n ≤ p*l*(S*Ebr+Z*OB+errHit) +
    2*(Ttail*u^M+(J:ℝ)^2*(Real.exp (C1+1)*η*e1 n*(dn n)⁻¹+ζ n)) := hf
  have hbound := hfixed.trans (add_le_add_left hscaled (2*(Ttail*u^M+(J:ℝ)^2*(Real.exp (C1+1)*η*e1 n*(dn n)⁻¹+ζ n))))
  change obsRead i n ≤ Cmain*l*(η*τ^(-a)*u^σ+Real.sqrt u*τ)+Kerr*l*u^M+err n
  have hz1 : 0≤p*l*(1+G)*A*CE*Real.sqrt u*τ := by positivity
  have hz2 : 0≤p*l*(1+G)*(12*R*CO)*η*τ^(-a)*u^σ := by positivity
  have hz3 : 0≤2*Ttail*(l-1)*u^M := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) (Real.rpow_nonneg hu'.le _)
  dsimp [errHit,OB,S,Z,err,Cmain,Kerr] at hbound ⊢
  simp only [div_eq_mul_inv] at *
  nlinarith only [hbound,hz1,hz2,hz3]

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.sample_upper_original_conditional

