import R5WhiteJoin
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Fields
open DotCM.Mix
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

theorem gaussian_ordered {γ C q b L : ℝ}
    (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 ≤ C)
    (hq : 2*γ < q) (hqa : q < 2) :
    ∃ ξ₀ U δ A B p R : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧ 0 < R ∧
    ∀ {ξ : ℝ} (hξ : 0 < ξ),
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws WhiteData) (_ : IsMarkovKernel K) (r : Strong.Reader WhiteData)
      (_hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r),
    Strong.WhiteRestart.{w} ρ r ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
      (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (_hh : 0 < h)
      {w : WhiteData → ℝ} (_mw : Measurable[arrayPast W s] w)
      {x : ℝ} {N : ℕ} (_eq : (h:ℝ) = b^N) (_small : ξ ≤ (h:ℝ)^(Physical.powerIndex 2 γ)*ξ₀)
    (_box : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      Physical.focus h (Physical.powerIndex 2 γ) x (initialAt W r μ s ω) ∈ Local18.box L)
    (_start : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
       gridEvent x (Physical.powerIndex 2 γ) b C N (atState r μ s (whiteRecord W ω)))
    (_order : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      ∀ u, (atState r μ (s+u) (whiteRecord W ω)).toMeasure ≤
        (atState r μ (s+u) (edit (physical s h x) (whiteRecord W ω))).toMeasure),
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
    gaussian_weak.{w} hγ hL hb hb' hc hq hqa
  refine ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,?_⟩
  intro ξ hξ
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain hξ
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F W iF iR μ s h hh w mw x N eq small hbox start order
  obtain ⟨ord,join⟩ := white_join W (s:=s) (x:=x) hξ hγ hr μ hh mw order
  obtain ⟨fin,main⟩ := H W μ s hh mw eq small hbox start ord
  obtain ⟨u,H₀,d,weak⟩ := join fin.finite
  exact main d weak

end DotCM.Fields
#check @DotCM.Fields.gaussian_ordered
#print axioms DotCM.Fields.gaussian_ordered
