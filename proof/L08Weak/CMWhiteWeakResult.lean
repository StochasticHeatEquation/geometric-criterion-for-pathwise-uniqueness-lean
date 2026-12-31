import CMWhitePhysical
import L08Weak.CMWhiteFromWeak
import L08Weak.CMSpatialData

/-! Physical Gaussian result from path data and the signed weak tests.
The input noise and random start are unchanged. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

set_option maxHeartbeats 5500000 in
theorem gaussian_weak {γ C q b L : ℝ}
    (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 ≤ C)
    (hq : 2*γ < q) (hqa : q < 2) :
    ∃ ξ₀ U δ A B p R : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧ 0 < R ∧
    ∀ {ξ : ℝ} (hξ : 0 < ξ),
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws WhiteData) (_ : IsMarkovKernel K) (r : Strong.Reader WhiteData)
      (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r),
    Strong.WhiteRestart.{w} ρ r ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
      (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
      {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w)
      {x : ℝ} {N : ℕ} (_eq : (h:ℝ) = b^N) (_small : ξ ≤ (h:ℝ)^(Physical.powerIndex 2 γ)*ξ₀)
    (_box : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      Physical.focus h (Physical.powerIndex 2 γ) x (initialAt W r μ s ω) ∈ Local18.box L)
    (_start : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
       gridEvent x (Physical.powerIndex 2 γ) b C N (atState r μ s (whiteRecord W ω))),
    let B₀ := physical s h x
    let V := newWhite W s
    let g := initialAt W r μ s
    let C₀ := atCut B₀ (physical_bounds s hh x).2.1
    let X₀ := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let Y₀ := translated V g (solution r) C₀
    let f := atZoom W w h (Physical.powerIndex 2 γ) x X₀
    let f' := atZoom W w h (Physical.powerIndex 2 γ) x Y₀
    let S := whiteCharge ((h:ℝ)^(-(Physical.powerIndex 2 γ))*ξ) γ (both_meas W hξ hγ hr μ s hh mw (Physical.powerIndex 2 γ) x).2
    ∀ (_order : ∀ᵐ ω ∂P, ∀ᵐ z ∂boxLaw, f (ω,z) ≤ f' (ω,z)),
    FiniteCharge P S q ∧
    ∀ {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    (_d : SpatialData P (originalZoom F s hh) γ
      (relative W r μ s h (Physical.powerIndex 2 γ) x w) u H)
    (_weak : ∀ g : DotCMCompact.SignedMild.WhiteInput (Zoom.noise (newWhite W s) hh x)
      (Tail.window 0 1 H), DotCMCompact.SignedMild.WeakWhiteSigned g
      (relative W r μ s h (Physical.powerIndex 2 γ) x w) 0 (finiteVersion S)),
    let t := s+h
    let E := physical s h x
    let X := atState r μ t
    let Y := X ∘ edit E
    let Δ := delta w X Y
    let M := normMass h ((Physical.powerIndex 2 γ)+1/2) Δ
    let J := normFourth h ((Physical.powerIndex 2 γ)+1/2) x Δ
    let H := failed h x (Physical.powerIndex 2 γ) U X Δ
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
        0 < η.real univ ∧ (h:ℝ)^((Physical.powerIndex 2 γ)+1/2)*δ ≤ η.real univ ∧ η.real univ ≤ (h:ℝ)^((Physical.powerIndex 2 γ)+1/2)*A ∧
        Integrable (fun y => |y-x|^4) η ∧
        (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*(h:ℝ)^2 ∧ X z ∈ profile h x (Physical.powerIndex 2 γ) U) ∧
      (∀ᵐ ω ∂P, ∀ u,
        atState r μ (t+u) (whiteRecord W ω) =
          (r (X (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u ∧
        atState r μ (t+u) (edit E (whiteRecord W ω)) =
          (r (Y (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u) := by
  obtain ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,Hmain⟩ :=
    gaussian_physical.{w} hγ hL hb hb' hc hq hqa
  refine ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,?_⟩
  intro ξ hξ
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain hξ
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F W iF iR μ s h hh w mw x N eq small hbox start B₀ V g C₀ X₀ Y₀ f f' S order
  obtain ⟨hs₀,main⟩ := H W μ s hh mw eq small hbox start order
  refine ⟨hs₀,?_⟩
  intro u H₀ e weak
  let k := Physical.powerIndex 2 γ
  have ad := relative_on_zoom W hξ hγ hr μ s hh k x mw
  have hz := relative_zero W hξ hγ hr μ s hh k x w
  have d := make_field (by norm_num : (0:ℝ)<2) (by linarith [hγ.1] : 0 ≤ γ)
    (by linarith [hγ.1]) (by linarith [hγ.2]) ad hz e
  have hs₁ : supportedBox P S := white_support P ((h:ℝ)^(-k)*ξ) γ
    (both_meas W hξ hγ hr μ s hh mw k x).2
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  let W₀ := Zoom.noise (newWhite W s) hh x
  obtain ⟨ι,iι,β,J,M,d₁,hJ,hM,prefixProof⟩ :=
    white_equation d hs₀ hs₁ (weak (DotCMCompact.SignedMild.white_window W₀ d.coeff d.clock))
  exact main d₁ hJ hM prefixProof

end DotCM.Mix
#check @DotCM.Mix.gaussian_weak
#print axioms DotCM.Mix.gaussian_weak
