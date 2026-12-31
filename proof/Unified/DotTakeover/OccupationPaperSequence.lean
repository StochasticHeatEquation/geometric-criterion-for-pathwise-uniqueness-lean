import Unified.DotTakeover.OccupationPaperActual
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Unified.DotTakeover.SampleUpper
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid samplingUnit_pos sampling_bad_mass_tendsto badMassError)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1000000

/-- Original occupation on each fixed physical grid. The error is common
over every center, time and arbitrary adapted first-hit event, and tends
to zero at fixed i. Only the original first short-Laplace test premise,
with its relative error, remains. -/
theorem occupation_paper_sequence {α γ : ℝ}
    {Ωn : ℕ→Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Xn Yn : ∀ n, Paths.Process (Ωn n)} {un wn : ∀ n, Paths.Field (Ωn n)}
    {μn νn : ℕ→FM} {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α} {Bn : ℕ→Strong.Fixed α}
    {dn kn : ℕ→ℝ} (adm : RootAux.Admissible α γ)
    (hX : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (μn n) (Xn n) (un n))
    (hY : ∀ n, SchemePath (Ln n) (Bn n).scheme γ (νn n) (Yn n) (wn n))
    (ho : ∀ n, ∀ᵐ w ∂Pn n, ∀ t, (Yn n t w : Measure ℝ)≤(Xn n t w : Measure ℝ))
    (hd : ∀ n, 0<dn n) (hdeq : ∀ n, ((μn n).mass:ℝ)-((νn n).mass:ℝ)=dn n)
    (hd0 : Tendsto dn atTop (𝓝 0)) (hk : Tendsto kn atTop atTop)
    {G : ℝ} (hG : ∀ n, (∫ w, min (kn n) (Real.log (ratio (Xn n) (Yn n) (dn n) 2 w))
      ∂Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2)<G)
    (g : PaperGrid) (hi : 2≤g.i) (hD0 : 4≤g.D0) (hJ : 0<g.J (massPower α γ)) (hb : 0<g.bStar)
    (H0 c0 C0 C1 R C M : ℝ) (hH0 : 1≤H0) (hC1 : 0≤C1) (hR : 8≤R)
    (hC : 0≤C) (hM : 0<M)
    (e : ℕ→ℝ) (he : ∀ n, 0≤e n) (he0 : Tendsto (fun n => e n/dn n) atTop (𝓝 0))
    (hShort : ∀ᶠ n in atTop, ∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
      Unified.Hit27.ShortError ((ordinaryRealizedKernel adm (Ln n) (Bn n)) ((j:ℝ≥0)*g.Δ (massPower α γ)))
        (innerTest x R g.q g.bStar) ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) C (e n)) :
    ∃ ε : ℕ→ℝ, (∀ n, 0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4≤t → t≤3/2 → ∀ x : ℝ, |x|≤2 →
        let gp : PaperGrid := {g with t:=t}
        ∀ H : ℕ→Set (Ωn n), (∀ j, MeasurableSet[Fn n (paperOccTime gp α γ j)] (H j)) →
        let Q := Bias.law (Pn n) (ratio (Xn n) (Yn n) (dn n)) 2
        paperOccPost Q (Xn n) (Yn n) gp α γ H0 c0 C0 C1 R x H ≤
          (1+Real.exp (C1+1)*C)*(1+Real.log (g.J (massPower α γ)))*paperOccFirst Q (Xn n) (Yn n) gp α γ H0 c0 C0 C1 R x H+
          Real.exp (C1+1)*tailConstant (admissible_massPower_ge_one adm) hb.le hM*(g.q:ℝ)^M+ε n := by
  let η := (g.q:ℝ)^g.bStar
  let J := g.J (massPower α γ)
  have hu : 0<(g.q:ℝ) := NNReal.coe_pos.mpr (samplingUnit_pos g.i hD0)
  have hη : 0<η := Real.rpow_pos_of_pos hu _
  let ζ := fun n => badMassError (Pn n) (Xn n) (Yn n) (dn n) η
  have hζ : Tendsto ζ atTop (𝓝 0) := sampling_bad_mass_tendsto hX hY ho hd hdeq hd0 hk hG hη
  let ε := fun n => (J:ℝ)^2*(Real.exp (C1+1)*η*(e n/dn n)+ζ n)
  have hε : ∀ n, 0≤ε n := by
    intro n
    have hzn : 0≤ζ n := measureReal_nonneg
    have he' := he n
    have hd' := hd n
    unfold ε
    positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (((he0.const_mul (Real.exp (C1+1)*η)).add hζ).const_mul ((J:ℝ)^2))
  refine ⟨ε,hε,hε0,?_⟩
  filter_upwards [hShort] with n hn
  intro t ht ht' x hx gp H hH
  have hf := actual_occupation_paper_bound adm (hX n) (hY n) (ho n) (hd n) (hdeq n)
    gp hi hD0 hJ hb ht ht' H0 c0 C0 C1 R x C M (e n) hH0 hC1 hR hC hM (he n) H hH (hn x hx)
  have hqp : gp.q=g.q := rfl
  have hJp : gp.J (massPower α γ)=J := rfl
  simpa only [hqp,hJp,ε,ζ,η,div_eq_mul_inv,mul_assoc] using hf
end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.occupation_paper_sequence

