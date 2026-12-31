import R5Transport
import R5Charge
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (WhiteData whiteRecord white_meas WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {s h : ℝ≥0} {x : ℝ} {w : WhiteData → ℝ}

open Unified.Gaussian DotCMCompact.SignedMild
set_option maxHeartbeats 3500000 in
theorem white_join (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (hh : 0 < h) (mw : Measurable[arrayPast W s] w) :
    let k := Physical.powerIndex 2 γ
    let Z := whiteRecord W
    let E := physical s h x
    let D := edit E ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    let V := newWhite W s
    let d := initialAt W r μ s
    let C := boxCut s hh x
    let X₀ := fun t ω => solution r (d ω) (Couple.whiteCode V ω) t
    let Y₀ := translated V d (solution r) C
    let S := whiteCharge ((h:ℝ)^(-k)*ξ) γ (both_meas W hξ hγ hr μ s hh mw k x).2
    let Δ := relative W r μ s h k x w
    (∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) →
    (∀ᵐ ω ∂P, ∀ᵐ q ∂boxLaw, atZoom W w h k x X₀ (ω,q) ≤ atZoom W w h k x Y₀ (ω,q)) ∧
    ((∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) →
      ∃ (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ),
        SpatialData P (originalZoom F s hh) γ Δ u H ∧
        ∀ g : WhiteInput (Zoom.noise V hh x) (Tail.window 0 1 H),
          WeakWhiteSigned g Δ 0 (finiteVersion S)) := by
  intro k Z E D z A V d C X₀ Y₀ S Δ ho
  refine ⟨white_box W hξ hγ hr μ hh mw k ho,?_⟩
  intro hfin
  let G := Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)
  let b := zoomFixed (whole hξ) hh k x
  let U := Zoom.field h k x (leftDensity X₀)
  let U' := Zoom.field h k x (leftDensity Y₀)
  have hA : MeasurableSet[F s] A :=
    measurableSet_lt measurable_const (mw.comp (array_known W s))
  have hA' : MeasurableSet[G 0] A := by
    unfold G
    rwa [Shift.const,add_zero]
  have hA'' : MeasurableSet[originalZoom F s hh 0] A := by
    rwa [originalZoom_time,mul_zero,add_zero]
  obtain ⟨_,sol,he,_,py,tr⟩ := gaussian_source_at_cut W hξ hγ hr μ E
    (physical_bounds s hh x).1 (physical_bounds s hh x).2.1
  have hxy : ∀ᵐ ω ∂P, ∀ t, cut s (z ∘ Z) t ω = X₀ t ω ∧ cut s (z ∘ D) t ω = Y₀ t ω :=
    he.mono fun _ e => e.2
  have hxy' : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X₀ t ω).toMeasure ≤ (Y₀ t ω).toMeasure := by
    filter_upwards [hxy,ho] with ω e o hω t
    rw [← (e t).1,← (e t).2]
    exact o hω t
  have hm : ∀ᵐ ω ∂P, ∀ t, Δ t ω = selected A (Zoom.process h k x X₀) (Zoom.process h k x Y₀) t ω := by
    have m : ∀ᵐ ω ∂P, ∀ t, Δ t ω = selected A (view s h k x (z ∘ Z)) (view s h k x (z ∘ D)) t ω := by
      apply matched hh _ ho
      intro t ω
      let B := atState r μ (s+h*t)
      exact ⟨restricted w B (B ∘ edit E) (Z ω),rfl,rfl⟩
    filter_upwards [m,hxy] with ω e ee t
    rw [e t]
    simp only [selected,view,Zoom.process,(ee (h*t)).1,(ee (h*t)).2]
  refine ⟨field A (read s h k x (z ∘ Z)) (read s h k x (z ∘ D)),coeff A b γ U U',?_,?_⟩
  · refine swap_coeff (white_spatial W hξ hγ hr μ hh mw ho)
      (coeff_pred b γ hA'' (Zoom.field_predictable hh k x sol.data.predictable)
        (Zoom.field_predictable hh k x py.predictable)) ?_
    filter_upwards [hxy] with ω e t y
    exact swap_slope A b γ (swap_field (X:=X₀) (z:=z ∘ Z) (fun u => (e u).1) t)
      (swap_field (X:=Y₀) (z:=z ∘ D) (fun u => (e u).2) t) y
  intro g
  apply swap_weak _ hm
  refine white_raw (W:=V) (X:=X₀) (Y:=Y₀) hξ hγ hh x sol py.predictable C ?_ hA' hxy' ?_ g
  · intro φ hf
    obtain ⟨p,i,hp⟩ := tr φ hf
    exact ⟨p,i,hp.mono fun ω e t => ⟨(e t).2.2.2.1,(e t).2.2.2.2.2⟩⟩
  intro φ hf
  obtain ⟨p,_,hp⟩ := tr _ (Zoom.isTest hh x hf)
  filter_upwards [hp,hfin] with ω e hω t _
  exact charge_change W (Y:=Y₀) (w:=w) hξ hγ s hh x p hf t ω (e (h*t)).2.2.2.2.1
    (both_meas W hξ hγ hr μ s hh mw k x).2 hω

end DotCM.Fields
#check @DotCM.Fields.white_join
#print axioms DotCM.Fields.white_join
