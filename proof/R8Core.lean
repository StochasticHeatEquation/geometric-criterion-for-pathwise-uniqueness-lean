import R8Local
import R8Read
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)

def atRead (s h : ℝ≥0) (k x : ℝ) (z : Strong.Cad) (t : ℝ≥0) (y : ℝ) :=
  read s h k x (fun _ : Unit => z) t () y

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] m in
theorem read_point (s h : ℝ≥0) (k x : ℝ) (z : Ω → Strong.Cad) (ω : Ω) (d : ℝ≥0) (y : ℝ) :
    read s h k x z d ω y = atRead s h k x (z ω) d y := rfl

theorem upper_local (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (k : ℝ) :
    Paths.PredictableField (originalZoom F s hh).predictable
      (read s h k x (upperReader N r μ L T)) := by
  apply read_pred s hh
  intro t
  exact ((Gate.state_known N (b:=b) ha hr μ t).comp (Gate.upward_known N p t)).comp
    (Gate.mark_known N t)

theorem stable_effect (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    let k := Physical.powerIndex α.val γ
    let X := view s h k x (fun ω => r (μ,fullArray N .all ω))
    let Y := view s h k x (upperReader N r μ L T)
    let v := read s h k x (upperReader N r μ L T)
    ∀ f, IsTest f →
      let g := testMark (zoomFixed b hh k x) γ f v
      ∃ J, Compensated (Gate.localPRM N s hh x) g J ∧ ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0),
        IntegrableOn (drift Y f ω) (Ioc 0 (t:ℝ)) volume ∧
        pair (Y t ω) f = pair (X 0 ω) f +
          1/2 * (∫ d in Ioc (0:ℝ) (t:ℝ),drift Y f ω d) + (J t ω - J 0 ω) +
          (localEffect N s hh x hc g t ω - localEffect N s hh x hc g 0 ω) := by
  intro k X Y v f hf g
  let R := picked N s hh x hc
  let z := standardReader α r μ
  let Y' := view s h k x z
  let v' := read s h k x z
  let g' := testMark (zoomFixed b hh k x) γ f v'
  let : (originalZoom F s hh).IsComplete P := by unfold originalZoom; infer_instance
  let : (originalZoom F s hh).IsRightContinuous := by unfold originalZoom; infer_instance
  let : (originalZoom (DS5.Config.F α) s hh).IsComplete (probLaw α) := by
    unfold originalZoom; infer_instance
  obtain ⟨I,hi,e⟩ := stable_read (driver α) (b:=b) ha hr μ s hh x f hf
  have er := reader_eq N (b:=b) ha hr p
  have eg : ∀ᵐ ω ∂P, ∀ q, g' (R ω,q) = g (ω,q) := by
    filter_upwards [er] with ω ew q
    have hu : v' q.1 (R ω) q.2.1 = v q.1 ω q.2.1 := by
      rw [show v' = read s h k x z by rfl,read_point,show z (R ω) = upperReader N r μ L T ω from ew]
      rfl
    simp only [g',g,testMark,markField,amplitude,hu]
  obtain ⟨J,j,d⟩ := edited_exists (picked_ae N s hh x hc) (local_replaced N s hh x hc g)
    eg hi (testMark_pred _ _ hf (upper_local N (b:=b) ha hr p k))
  refine ⟨J,j,?_⟩
  filter_upwards [er,picked_ae N s hh x hc e,d,past_at_point N (b:=b) ha hr p] with ω ew ea ej h0 t ht
  have ey (u : ℝ≥0) : Y' u (R ω) = Y u ω :=
    congrArg (fun z : Strong.Cad => Physical.focus h k x (z.val (s+h*u))) ew
  have ey₀ : Y 0 ω = X 0 ω := by
    change Physical.focus h k x ((upperReader N r μ L T ω).val (s+h*0)) =
      Physical.focus h k x ((r (μ,fullArray N .all ω)).val (s+h*0))
    rw [mul_zero,add_zero,h0.1]
  have ed : drift Y' f (R ω) = drift Y f ω := by funext y; rw [drift,drift,ey]
  have h₁ : IntegrableOn (drift Y' f (R ω)) (Ioc 0 (t:ℝ)) volume ∧
      pair (Y' t (R ω)) f = pair (Y' 0 (R ω)) f +
        1/2 * (∫ d in Ioc (0:ℝ) (t:ℝ),drift Y' f (R ω) d) + (I t (R ω) - I 0 (R ω)) := ea t ht
  rw [ed,ey,ey,ey₀] at h₁
  refine ⟨h₁.1,?_⟩
  rw [h₁.2,show I t (R ω) = _ from ej t,show I 0 (R ω) = _ from ej 0]
  ring

end DotCM.Fields
#check @DotCM.Fields.read_point
#print axioms DotCM.Fields.read_point
#check @DotCM.Fields.upper_local
#print axioms DotCM.Fields.upper_local
#check @DotCM.Fields.stable_effect
#print axioms DotCM.Fields.stable_effect
