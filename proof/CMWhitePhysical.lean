import CMWhiteBoxed
import CMActualDomain

/-! Gaussian branch with the physical regularization threshold, the
boxed grid state, and the conditional source integrability proved. -/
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
theorem gaussian_physical {γ C q b L : ℝ}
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
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] {β : HilbertBasis ι ℝ ℝ}
    (d : DifferenceEq P (originalZoom F s hh) 2 γ 1 S
      (relative W r μ s h (Physical.powerIndex 2 γ) x w) u H J M)
    (_j : Tail.Walsh (Zoom.noise (newWhite W s) hh x) β d.coeff d.clock J)
    (_z : Tail.Walsh (Zoom.noise (newWhite W s) hh x) Conv.basis (Pair.heat_pred d.coeff 1)
      (Pair.heat_fin (by norm_num : (0:ℝ)<2) d.clock) M)
    (_weak : Prefix S P (relative W r μ s h (Physical.powerIndex 2 γ) x w) 1
      ((SHEUnified.Group11.Source.WhiteData.through (Zoom.noise (newWhite W s) hh x)
        d.coeff (equation_energy d)).noise 1)),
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
  obtain ⟨l,U₀,hl,hl',heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  obtain ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,Hmain⟩ :=
    gaussian_boxed.{w} hγ hL hb hb' hc hq hqa
  refine ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,?_⟩
  intro ξ hξ
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain hξ
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P iP F W iF iR μ s h hh w mw x N eq small hbox start
  have h1 : 1 ≤ q := by linarith [hγ.1]
  have hi := unedited_white_box W hξ hγ hr (show DS5.Physical.HeatBox L l U₀ from heat)
    hl hl' h1 hqa μ s hh mw x hbox
  intro B₀ V g C₀ X₀ Y₀ f f' S order
  let k := Physical.powerIndex 2 γ
  have hq' : 1 < q := by linarith [hγ.1]
  have hγ₀ : 0 < γ := by linarith [hγ.1]
  have hb₀ := reader_box W hξ hγ hr μ s hh mw k x hi order
  have hfin : FiniteCharge P S q :=
    white_ready (by positivity : 0 ≤ (h:ℝ)^(-k)*ξ) hγ₀ hγ.2 hq'
      (both_meas W hξ hγ hr μ s hh mw k x).2 (atZoom_nonneg W w h k x Y₀) hb₀
  refine ⟨hfin,?_⟩
  intro u C₁ J M ι iι β d j z weak
  have gs := start.mono (fun _ hw he => (grid_event_iff hb _).mp (hw he))
  exact H W μ s hh mw eq (physical_small hh hξ₀ small).2 hbox gs order
    (complete_moment d hfin) j z weak

end DotCM.Mix
#check @DotCM.Mix.gaussian_physical
#print axioms DotCM.Mix.gaussian_physical
