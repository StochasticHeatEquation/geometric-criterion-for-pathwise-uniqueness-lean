import R11White
import R9Rectangle
import DS5R16Grid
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

theorem gaussian_actual_rectangle {γ C b L : ℝ}
    (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 ≤ C) :
    ∃ ξ₀ U δ A B p R : ℝ, 0 < ξ₀ ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < p ∧ 0 < R ∧
    ∀ {ξ : ℝ} (hξ : 0 < ξ),
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Strong.Laws WhiteData) (_ : IsMarkovKernel K) (r : Strong.Reader WhiteData)
      (_hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r),
    Strong.WhiteRestart.{0} ρ r ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
      {F₀ : Filtration ℝ≥0 m} (W₀ : WhiteNoise P₀ F₀) [F₀.IsComplete P₀] [F₀.IsRightContinuous]
      (ν : Measure Unit) [IsProbabilityMeasure ν],
    let W := Canon.driver W₀ ν
    let P := Canon.law W₀ ν
    let F := Canon.history W₀ ν
    ∀ (μ : Strong.State) (X₀ : Paths.Process (Canon.Sample W₀ ν))
      (u₀ : Paths.Field (Canon.Sample W₀ ν)), Series.WhitePath W (whole hξ).scheme γ μ X₀ u₀ →
    ∀ (h : ℝ≥0) (_hh : 0 < h) (N : ℕ), (h:ℝ) = b^N → ξ ≤ (h:ℝ)^(Physical.powerIndex 2 γ)*ξ₀ →
      ∀ (β : ℝ) (V : RectangleScreen.Label h → Canon.Sample W₀ ν → ℝ),
      DS5.RealRows.Eligible F X₀ V (Physical.powerIndex 2 γ) β L b C N →
      ∀ i : RectangleScreen.Label h,
    let s := RectangleScreen.t i - h
    let x := RectangleScreen.x i
    s+h = RectangleScreen.t i ∧
    (∀ᵐ z ∂P, ∀ t, atState r μ t (whiteRecord W z) = X₀ t z) ∧
    ∃ w : WhiteData → ℝ, Measurable[arrayPast W s] w ∧ V i =ᵐ[P] w ∘ whiteRecord W ∧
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
      (∀ᵐ ω ∂P, 0 < V i ω → p/2 ≤ P[ticket W S | F s] ω) ∧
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
    gaussian_local_noise_change.{0} hγ hL hb hb' hc
  refine ⟨ξ₀,U,δ,A,B,p,R,hξ₀,hU,hδ,hA,hB,hp,hR,?_⟩
  intro ξ hξ
  obtain ⟨ρ,hρ,K,hK,r,hr,hs,H⟩ := Hmain hξ
  refine ⟨ρ,hρ,K,hK,r,hr,hs,?_⟩
  intro Ω m P₀ iP F₀ W₀ iF iR ν iν W P F μ X₀ u₀ sol h hh N eq small β V ev i s x
  obtain ⟨time,_,_,_⟩ := RectangleScreen.coordinates (NNReal.coe_pos.mpr hh) i
  have hu : (h:ℝ) ≤ 1 := eq.trans_le (pow_le_one₀ hb.le hb'.le)
  have ht : h ≤ RectangleScreen.t i := NNReal.coe_le_coe.mp (by linarith)
  have mv : Measurable[F s] (V i) := by
    have m' := ev.1 i
    rw [Real.toNNReal_coe] at m'
    exact m'
  have support : ∀ z, 0 < V i z →
      Screen h (Physical.powerIndex 2 γ) x b C L N (X₀ s z) := by
    intro z hz
    have a := ev.2.2.2 i z hz
    rw [Real.toNNReal_coe] at a
    exact a
  obtain ⟨w,mw,e,box,start⟩ := white_rectangle W₀ ν s (U:=X₀ s) eq mv (ev.2.1 i) support
  have same : ∀ᵐ z ∂P, ∀ t, atState r μ t (whiteRecord W z) = X₀ t z :=
    (Strong.white_original (b:=whole hξ) sol hr).2
  have onBox : ∀ᵐ z ∂P, 0 < w (whiteRecord W z) →
      Physical.focus h (Physical.powerIndex 2 γ) x (initialAt W r μ s z) ∈ Local18.box L := by
    filter_upwards [same,box] with z a c hz
    have f : initialAt W r μ s z = X₀ s z := a s
    rw [f]
    exact c hz
  have onGrid : ∀ᵐ z ∂P, 0 < w (whiteRecord W z) →
      gridEvent x (Physical.powerIndex 2 γ) b C N (atState r μ s (whiteRecord W z)) := by
    filter_upwards [same,start] with z a c hz
    rw [a s]
    exact c hz
  refine ⟨tsub_add_cancel_of_le ht,same,w,mw,e,?_⟩
  obtain ⟨Z,mZ,coord,mS,mT,mt,mu,left,right,inj,image,hcap,ml,l0,lz,bd,density,cp,rest⟩ :=
    H W μ s hh mw eq small onBox onGrid
  refine ⟨Z,mZ,coord,mS,mT,mt,mu,left,right,inj,image,hcap,ml,l0,lz,bd,density,cp,?_,rest⟩
  filter_upwards [cp,e] with z hpz ez hz
  have pos : 0 < w (whiteRecord W z) := by rw [ez] at hz; exact hz
  rw [Set.indicator_of_mem pos] at hpz
  exact hpz

end DotCM.Fields
#check @DotCM.Fields.gaussian_actual_rectangle
#print axioms DotCM.Fields.gaussian_actual_rectangle
