import Unified.Local16.ShortLaplaceUniform14

/-! Hit oscillation with a common physical kernel. The constants in the
threshold are chosen before the regularizations, grid, and remainder power.
The only relative-rate requirement is the original little-o condition. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05
open Unified.Laplace30
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

/-- Comparison for the very paths supplied in the original problem. -/
theorem actual_order_of_starts_direct {α γ : ℝ}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {z w : Paths.Field Ω}
    (ok : RootAux.Admissible α γ) (hX : SchemePath D B.scheme γ μ X z)
    (hY : SchemePath D B.scheme γ ν Y w) (h : ν.toMeasure ≤ μ.toMeasure) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) := by
  cases D with
  | white W =>
    obtain ⟨_,_,_,_,_,_,_,H⟩ := Strong.white_on_every_input.{u} B ok
    obtain ⟨_,hs⟩ := H W
    filter_upwards [((hs μ).2.2.2.1 hX).1,((hs ν).2.2.2.1 hY).1,
      (hs ν).2.2.2.2 μ h] with ω hμ hν hle
    intro t
    rw [← hν t,← hμ t]
    exact hle t
  | @marked a N =>
    obtain ⟨_,_,_,_,_,_,_,H⟩ := Strong.marked_on_every_input.{u} a B ok
    obtain ⟨_,hs⟩ := H N
    filter_upwards [((hs μ).2.2.2.1 hX).1,((hs ν).2.2.2.1 hY).1,
      (hs ν).2.2.2.2 μ h] with ω hμ hν hle
    intro t
    rw [← hν t,← hμ t]
    exact hle t


/-- Original conditional theorem: its prescribed relative short-Laplace error is the only analytic premise not supplied by the actual solution and standing paper assumptions. -/
theorem hit_oscillation_original_direct {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (Cshort : ℝ) (hCs' : 0 ≤ Cshort) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ωn : ℕ → Type u} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ → FiniteMeasure ℝ} {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ → Local16.Strong.Fixed α} {dn kn : ℕ → ℝ}, HitLimit27.Exhausts Bn →
    ∀ (_hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (_hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (_hord : ∀ n, (νn n).toMeasure ≤ (μn n).toMeasure)
    (_hd : ∀ n, 0 < dn n) (_hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (_hd0 : Tendsto dn atTop (𝓝 0)) (_hk : Tendsto kn atTop atTop) {G : ℝ}
    (_hG : ∀ n, (∫ ω, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 ω))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2) < G),
    ∃ K : ℕ → ℝ≥0 → Terminal, (∀ n, Hit27.Realized (Ln n) (Bn n) γ (K n)) ∧
    ∀ (g : PaperGrid) (R : ℝ), 4 ≤ g.D0 → 7 ≤ |Real.log (g.q:ℝ)| → 8 ≤ R →
      0 < g.bStar → 0 < g.J (massPower α γ) →
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) →
      Tendsto (fun n => e n / dn n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 →
        ∀ x : ℝ, |x| ≤ 2 → let gp : PaperGrid := {g with t:=t}
        ∀ i : Fin (gp.J (massPower α γ)),
          Hit27.ShortError (K n (gp.T-gp.v (massPower α γ) i))
            (Hit27.test x R gp.q gp.bStar)
            ((gp.T-gp.v (massPower α γ) i:ℝ≥0):ℝ) (massPower α γ) Cshort (e n)) →
      ∀ C1 : ℝ, 0 ≤ C1 →
      let Ctail := Hit27.leading C C1
      ∀ M : ℝ, 0 < M →
      let CM := Hit27.remainder g.bStar (M+1) (C1+1)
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
  obtain ⟨C,hC,Hall⟩ := Hit27.hit_exceedance_tail_actual.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro Ωn mn Fn Pn ip iF jF Xn Yn un wn μn νn Ln Bn dn kn hex
    hX hY hord hd hdeq hd0 hk G hG
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have ho : ∀ n, ∀ᵐ ω ∂Pn n, ∀ t,
      (Yn n t ω : Measure ℝ) ≤ (Xn n t ω : Measure ℝ) :=
    fun n => actual_order_of_starts_direct (B:=Bn n) ok (hX n) (hY n) (hord n)
  obtain ⟨K,hA,_,tail⟩ := Hall (D:=Ln) (B:=Bn) hex hX
  have hK : ∀ n, Hit27.Realized (Ln n) (Bn n) γ (K n) := fun n => (hA n).realization
  refine ⟨K,hK,?_⟩
  intro g R hD0 hl hR hb hJ e he hrel hshort C1 hC1 Ctail M hM CM
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hq1 : g.q ≤ 1 := samplingUnit_le_one g.i hD0
  have hΔ : 0 < (g.Δ (massPower α γ):ℝ) := samplingDelta_pos hq _ _
  have hη : 0 < g.η := samplingEta_pos hq g.bStar
  have hgap := Hit27.gap_pos
  have hCt : 0 ≤ Ctail := by unfold Ctail Hit27.leading; positivity
  have hCM : 0 ≤ CM := by unfold CM Hit27.remainder Hit27.outsideRate; positivity
  obtain ⟨r,hr,_,hr0,high⟩ :=
    tail g.q R g.bStar hq hq1 hl hR hb.le (g.Δ (massPower α γ)) hΔ
  let z := fun n => r n / Hit27.gap
  have hz : ∀ n, 0 ≤ z n := fun n => div_nonneg (hr n) hgap.le
  let ε := fun n => 8*z n+4*(Real.exp 1*g.η^2*(e n/dn n))+
    4*badMassError (Pn n) (Xn n) (Yn n) (dn n) g.η
  have hb0 := sampling_bad_mass_tendsto hX hY ho hd hdeq hd0 hk hG hη
  have hlow0 := low_error_vanish hrel (g.η^2)
  have hε : ∀ n, 0 ≤ ε n := by
    intro n
    unfold ε
    have hn : 0 ≤ badMassError (Pn n) (Xn n) (Yn n) (dn n) g.η := measureReal_nonneg
    have hd1 := hd n
    have he1 := he n
    have hz1 := hz n
    positivity
  refine ⟨ε,hε,hit_oscillation_error_tendsto hlow0 hr0 hb0,?_⟩
  filter_upwards [high,fixed_short_grid_uniform_from_ordinary ok K hK g R Cshort e hshort] with n hn hsn
  intro t ht ht' x hx gp H0 c0 C0 A hAA
  have htail := paperGrid_tail_from_L27 (α:=α) (γ:=γ) gp x R H0 c0 C0 C1 A C M _
    (hA n).adapted (ho n) (zero_le_one.trans hC) hC1 (hz n)
    (fun hs => L27_paperGrid_tail (P:=Pn n) (F:=Fn n) (X:=Xn n) (α:=α) (γ:=γ)
      gp x R C C1 M (z n) (fun hs => (hn x hx).2 C1 hC1 M gp.s1 hs) hs)
  have hout := hit_oscillation_fixed_short_conditional ok (hX n) (hY n) (hord n) (ho n)
    (hd n) (hdeq n) gp ht ht' hD0 hb hJ x R H0 c0 C0 C1 A Cshort Ctail
    hx hR hCs' hCt hAA CM M (z n) (e n) hCM hM (hz n) (he n) (hsn t ht ht' x hx) htail
  have hηeq : gp.η = g.η := rfl
  simpa only [ε,add_assoc,hηeq] using hout

#check @hit_oscillation_original_direct
#print axioms hit_oscillation_original_direct
end SHEG14.FirstHit
