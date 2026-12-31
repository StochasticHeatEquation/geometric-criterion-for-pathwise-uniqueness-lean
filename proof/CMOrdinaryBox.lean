import CMBoxCode
import CMTiltUpper

/-! The edited-field moment is a theorem for the actual B106
reader. The two unedited moments and order remain as hypotheses. -/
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

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

open Classical

def ordinaryBox (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0) (E : Set Ω)
    (u : Ω × Z → ℝ) (q m₀ M : ℝ) : Prop :=
  (∀ᵐ ω ∂P, Integrable (fun z => u (ω,z)) boxLaw ∧
    Integrable (fun z => u (ω,z)^q) boxLaw) ∧
  Integrable (average u) P ∧ Integrable (powerMean u q) P ∧
  ∀ᵐ ω ∂P, ω ∈ E → m₀ ≤ P[average u | F s] ω ∧ P[powerMean u q | F s] ω ≤ M

set_option maxHeartbeats 1700000 in
theorem reader_box (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w) (k x : ℝ)
    {q m₀ M : ℝ} :
    let B := physical s h x
    let V := newWhite W s
    let g := initialAt W r μ s
    let C := atCut B (physical_bounds s hh x).2.1
    let X := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let Y := translated V g (solution r) C
    let f := atZoom W w h k x X
    let f' := atZoom W w h k x Y
    let E := {ω | 0 < w (whiteRecord W ω)}
    ordinaryBox P F s E f q m₀ M →
    (∀ᵐ ω ∂P, ∀ᵐ z ∂boxLaw, f (ω,z) ≤ f' (ω,z)) →
    boxInputs P F s E f f' γ q m₀ M (gaussianPrice ((1-γ)⁻¹)+M) := by
  intro B V g C X Y f f' E hi horder
  obtain ⟨ise,ia,iq,hcond⟩ := hi
  let G := Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)
  let a := fun ω => (g ω,w (whiteRecord W ω))
  let u := ordinaryCode r h k x
  have e : G 0 = F s := by rw [show G 0 = F (s+0) from Shift.const F s 0,add_zero]
  have hw : Measurable[G 0] (w ∘ whiteRecord W) := by rw [e]; exact mw.comp (array_known W s)
  have ma : Measurable[G 0] a := (start_meas W hξ hγ hr μ s).prodMk hw
  have h0 : 0 < volume.real C.carrier := by
    unfold C
    rw [cut_vol]
    exact (physical_bounds s hh x).1
  have hs : ∀ z ∈ C.carrier, (0:ℝ) < z.1 := by
    intro z hz
    have h1 : (s:ℝ) < (s:ℝ)+z.1 := (physical_bounds s hh x).2.1 (forward s z) hz
    linarith
  have hu : f = usual V a u := rfl
  have hv : f' = plusField V a C u := by
    funext p
    dsimp only [f',Y,a,plusField,u,ordinaryCode,atZoom]
    rw [rawCode_shift]
    rfl
  have hpos : 0 < γ := by linarith [hγ.1]
  have hs₁ : ∀ᵐ ω ∂P, Integrable (fun z => usual V a u (ω,z)^q) boxLaw :=
    ise.mono fun ω hω => hω.2
  have hb := tilted_upper V C h0 hs ma (ordinaryCode_meas hr.measurable h k x)
    (ordinaryCode_nonneg r h k x) hpos hγ.2 hs₁ iq
  change (∀ᵐ ω ∂P, Integrable (fun z => plusField V a C u (ω,z)^(γ*q)) boxLaw) ∧
    Integrable (powerMean (plusField V a C u) (γ*q)) P ∧
    ∀ᵐ ω ∂P, P[powerMean (plusField V a C u) (γ*q) | G 0] ω ≤
      gaussianPrice ((1-γ)⁻¹) + P[powerMean (usual V a u) q | G 0] ω at hb
  rw [← hv,← hu,e] at hb
  obtain ⟨is',ip,hp⟩ := hb
  refine ⟨?_,ia,iq,ip,?_⟩
  · filter_upwards [ise,is',horder] with ω h1 h2 h3
    exact ⟨h1.1,h1.2,h2,h3⟩
  · filter_upwards [hcond,hp] with ω h1 h2 hw
    exact ⟨(h1 hw).1,(h1 hw).2,h2.trans (add_le_add le_rfl (h1 hw).2)⟩

end DotCM.Mix
#check @DotCM.Mix.reader_box
#print axioms DotCM.Mix.reader_box
