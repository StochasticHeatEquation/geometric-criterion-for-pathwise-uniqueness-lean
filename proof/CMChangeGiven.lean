import CMBranchGeometry
import CMImageSource

/-! Conditional Gaussian part of local-noise-change-proof.
Statement SHA256 d6a0c2fb8a7f75d310a6d734db7e6e87d5ed1c067b2a5ef25491b4d0c0d39a4f.
The scalar estimates in terminalEstimates are still required. They are not
assumed translations, conditional-law identities, or success events. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}


def terminalEstimates (s : ℝ≥0) (w M J : WhiteData → ℝ) (H : Set WhiteData)
    (c D q ε : ℝ) : Prop :=
  Integrable (M ∘ whiteRecord W) P ∧
  Integrable (fun ω => (M (whiteRecord W ω))^q) P ∧
  Integrable (J ∘ whiteRecord W) P ∧
  ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
    c ≤ P[M ∘ whiteRecord W | F s] ω ∧
    P[fun z => (M (whiteRecord W z))^q | F s] ω ≤ D ∧
    P[J ∘ whiteRecord W | F s] ω ≤ D ∧ P[ticket W H | F s] ω ≤ ε

def budget (c D q δ A B ε p R : ℝ) : Prop :=
  0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < ε ∧ 0 < p ∧ 0 < R ∧
    δ + (A^(q-1))⁻¹*D + A/B*D + A*ε + A*p ≤ c ∧ 1/R^2 ≤ p/2

theorem budget_exists {c D q : ℝ} (hc : 0 < c) (hd : 0 ≤ D) (hq : 1 < q) :
    ∃ δ A B ε p R : ℝ, budget c D q δ A B ε p R := by
  obtain ⟨δ,A,B,ε,p,h1,h2,h3,h4,h5,h6⟩ := success_constants hc hd hq
  obtain ⟨R,h7,h8⟩ := radius_exists h5
  exact ⟨δ,A,B,ε,p,R,h1,h2,h3,h4,h5,h7,h6,h8⟩

set_option maxHeartbeats 3100000 in
theorem gaussian_local_from_estimates
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    (x a k C : ℝ) {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w)
    {c D q δ A B ε p R : ℝ} (hq : 1 < q) (hb : budget c D q δ A B ε p R) :
    let t := s+h
    let E := physical s h x
    let X := atState r μ t
    let Y := X ∘ edit E
    let Δ := delta w X Y
    let M := normMass h a Δ
    let J := normFourth h a x Δ
    let H := failed h x k C X Δ
    terminalEstimates W s w M J H c D q ε →
    ∃ Z : WhiteData → ℝ, Measurable[arrayPast W t] Z ∧
      (∀ᵐ ω ∂P, Z (whiteRecord W ω) = W.value E ω / Real.sqrt (volume.real E.carrier)) ∧
      let S := plus E Z w R (good M J H δ A B)
      let T := minus E S
      let L := weight Z T
      MeasurableSet[arrayPast W t] S ∧ MeasurableSet[arrayPast W t] T ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (edit E) ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (undo E) ∧
      Function.LeftInverse (undo E) (edit E) ∧ Function.RightInverse (undo E) (edit E) ∧
      Set.InjOn (edit E) S ∧ T = edit E '' S ∧
      1 ≤ cap R ∧ Measurable L ∧ (∀ z, 0 ≤ L z) ∧ (∀ z ∉ T, L z = 0) ∧
      (∀ z ∈ T, (cap R)⁻¹ ≤ L z ∧ L z ≤ cap R) ∧
      (∀ d : WhiteData → ℝ, Measurable d → (∃ b, ∀ z, ‖d z‖ ≤ b) →
        Integrable (S.indicator (d ∘ edit E)) ρ ∧ Integrable (fun z => L z * d z) ρ ∧
        (∫ z, S.indicator (d ∘ edit E) z ∂ρ) = ∫ z, L z * d z ∂ρ) ∧
      (∀ᵐ ω ∂P, {ω | 0 < w (whiteRecord W ω)}.indicator (fun _ => p/2) ω ≤
        P[ticket W S | F s] ω) ∧
      (∀ z ∈ S, w (edit E z) = w z ∧ Z (edit E z) = Z z + 1 ∧
        let η := (Y z).toMeasure - (X z).toMeasure
        0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure ∧
        η + (X z).toMeasure = (Y z).toMeasure ∧
        0 < η.real univ ∧ (h:ℝ)^a*δ ≤ η.real univ ∧ η.real univ ≤ (h:ℝ)^a*A ∧
        Integrable (fun y => |y-x|^4) η ∧
        (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*(h:ℝ)^2 ∧ X z ∈ profile h x k C) ∧
      (∀ᵐ ω ∂P, ∀ u,
        atState r μ (t+u) (whiteRecord W ω) =
          (r (X (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u ∧
        atState r μ (t+u) (edit E (whiteRecord W ω)) =
          (r (Y (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u) := by
  intro t E X Y Δ M J H estimates
  obtain ⟨hi,hj,hl,hu⟩ := estimates
  obtain ⟨hδ,hA,hB,_,_,hR,hc,hp⟩ := hb
  have hst : s ≤ t := le_add_of_nonneg_right hh.le
  have ht : 0 < (h:ℝ) := hh
  have mx := state_known W hξ hγ hr μ t
  have md : Measurable[arrayPast W t] Δ :=
    delta_meas (mw.mono (arrayPast_mono W hst) le_rfl) mx (mx.comp (edit_past W t E))
  obtain ⟨mM,mJ,mH⟩ := diagnostics ht a x k C mx md
  have ms := good_meas mM mJ mH δ A B
  have h0 : ∀ᵐ z ∂P.map (whiteRecord W), 0 ≤ M z ∧ 0 ≤ J z := by
    filter_upwards with z
    dsimp only [M,J,normMass,normFourth]
    exact ⟨div_nonneg measureReal_nonneg (by positivity),
      div_nonneg ENNReal.toReal_nonneg (by positivity)⟩
  have prob := success_probability W hδ hA hB hq hc
    (mM.mono (arrayPast_le W t) le_rfl) (mJ.mono (arrayPast_le W t) le_rfl)
    (arrayPast_le W t _ mH) h0 hi hj hl hu
  obtain ⟨hv,hs,he⟩ := physical_bounds s hh x
  obtain ⟨Z,mZ,hz,hcap,mS,mT,med,mun,el,er,inj,im,sub,fixed,hz',mL,hn,hoff,hlim,integral⟩ :=
    gaussian_input_branch W E hv hst hs he mw ms hR.le
  refine ⟨Z,mZ,hz,mS,mT,med,mun,el,er,inj,im,hcap,mL,hn,hoff,hlim,?_,?_,?_,
    gaussian_post_cut W hξ hγ hr μ E hv t he⟩
  · have hx := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
    have eq := (Strong.white_original (b:=whole hξ) hx hr).1.map_eq
    rw [eq] at integral
    exact integral
  · exact branch_probability W E hv hs (arrayPast_le W t _ ms)
      (arrayPast_le W t _ mS) hR hp hz hz' prob
  · intro z hzS
    exact ⟨(fixed z hzS).1,(fixed z hzS).2,selected ht hδ hB.le A a x k C w X Y z (sub hzS)⟩

end DotCM.Mix
#check @DotCM.Mix.budget_exists
#print axioms DotCM.Mix.budget_exists
#check @DotCM.Mix.gaussian_local_from_estimates
#print axioms DotCM.Mix.gaussian_local_from_estimates
