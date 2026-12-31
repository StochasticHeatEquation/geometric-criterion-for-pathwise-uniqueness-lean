import R5StableRaw
import R5Transport
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild

def before (s h : ℝ≥0) (k x : ℝ) (z : Ω → Strong.Cad) :=
  Zoom.field h k x (fun t => leftDensity (Strong.track z) (s+t))

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] [IsMarkovKernel K] in
theorem before_at (s : ℝ≥0) (hh : 0 < h) (k x : ℝ) (z : Ω → Strong.Cad) (ω : Ω)
    {t : ℝ≥0} (ht : 0 < t) :
    before s h k x z t ω = read s h k x z t ω := by
  funext y
  unfold before read Zoom.field
  change _ * SHEUnified.Group22.PathReader.fromPath (s+h*t) (z ω).val _ = _
  rw [Gate.left_at_cut (z ω) s (mul_pos hh ht)]
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] [IsMarkovKernel K] in
theorem swap_positive (b : Strong.Fixed a) {A : Set Ω} {z : Ω → Strong.Cad} {k : ℝ}
    (d : SpatialData P (originalZoom F s hh) γ X u
      (coeff A b γ (read s h k x z) v))
    (hp : Tail.Pred (originalZoom F s hh) (coeff A b γ (before s h k x z) v)) :
    SpatialData P (originalZoom F s hh) γ X u (coeff A b γ (before s h k x z) v) := by
  refine ⟨d.cadlag,d.pred,d.left,?_,hp,d.square⟩
  filter_upwards [d.amplitude] with ω hω
  filter_upwards [hω,ae_restrict_mem measurableSet_Ioc] with t ht h₀
  filter_upwards [ht] with y hy
  rw [swap_slope A b γ (before_at s hh k x z ω (Real.toNNReal_pos.mpr h₀.1))
    (show v t.toNNReal ω = v t.toNNReal ω from rfl) y]
  exact hy

theorem stable_ordinary (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) :
    let k := Physical.powerIndex α.val γ
    let z := fun ω => r (μ,fullArray N .all ω)
    let X := view s h k x z
    let U := before s h k x z
    Paths.PredictableField (originalZoom F s hh).predictable U ∧
    ∀ f, IsTest f → ∃ I, Compensated (Gate.localPRM N s hh x)
      (fun p => markField 1 (amplitude (zoomFixed b hh k x).scheme γ U) f p.1 p.2) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), IntegrableOn (drift X f ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (X t ω) f = pair (X 0 ω) f +
          1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ),drift X f ω r) + (I t ω - I 0 ω) := by
  intro k z X U
  let u := fun t => leftDensity (Strong.track z) (s+t)
  have sol := Strong.marked_evolution (b:=b) (Strong.realize_marked N μ (b:=b) ha hr) s
  refine ⟨Zoom.field_predictable hh k x sol.data.predictable,?_⟩
  intro f hf
  obtain ⟨I,hi,h_dyn⟩ := sol.equation _ (Zoom.isTest hh x hf)
  have j := Zoom.Jump.integral_change hh (zoom_mark_integrand (a:=α) b hh ha.sub x f u) hi
  refine ⟨_,j,?_⟩
  filter_upwards [h_dyn] with ω hω t _
  obtain ⟨_,_,hd,he⟩ := hω.2 (h*t)
  have h0 := (hω.2 0).2.2.2
  have hz : I 0 ω = 0 := by
    simp at h0
    exact h0
  obtain ⟨hi',e⟩ := dilate_equation hh k x hf (X:=cut s z) (ω:=ω) (g:=(z ω).val s)
    (J:=I (h*t) ω) (B:=0) t hd (by rw [add_zero]; exact he)
  refine ⟨hi',?_⟩
  have e0 : X 0 ω = Physical.focus h k x ((z ω).val s) := by
    change Physical.focus h k x ((z ω).val (s+h*0)) = _
    rw [mul_zero,add_zero]
  rw [e0,mul_zero,hz,mul_zero,sub_zero]
  simp only [mul_zero,add_zero] at e
  exact e

end DotCM.Fields
#check @DotCM.Fields.before_at
#print axioms DotCM.Fields.before_at
#check @DotCM.Fields.swap_positive
#print axioms DotCM.Fields.swap_positive
#check @DotCM.Fields.stable_ordinary
#print axioms DotCM.Fields.stable_ordinary
