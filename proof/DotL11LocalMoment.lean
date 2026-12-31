import DotL11PhysicalLocal
import DF5Windows
import Unified.Local20.WindowStart
import Unified.Local20.WindowGeometry
import Unified.Local20.Witness
import MeasureInputs

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5.Original
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 2000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
universe w z
variable {K : Physical.Law} {α γ ρ k h s x ε C : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ ν : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

attribute [local instance] rectangleProb slabTimeProb slabSpaceProb
variable {l : ℝ}

/-- The restricted product including the endpoints is the original rectangle. -/
theorem field_int {a : Ω → FiniteMeasure ℝ} (ma : Measurable a)
    (ia : Integrable (fun ω => (a ω : Measure ℝ).real univ) P) :
    Integrable (Function.uncurry (Local20.initialField a)) (P.prod rectangle) := by
  have im : Integrable (fun ω => ((a ω).mass : ℝ)) P := by
    simpa only [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using ia
  have h0 := Local20.initial_field_int ma im
  rw [← Local20.Window.box_eq] at h0
  exact h0

theorem height_int (px : Paths.PathData P F α μ X u)
    (mx : firstMomentInput P F X u) (ix : massInput P μ X)
    (hh : 0 < h) (hs : 0 < s) (k x : ℝ) :
    Integrable (Function.uncurry (zoomHeight u h k s x)) (P.prod rectangle) := by
  let a : Ω → FiniteMeasure ℝ := fun ω => zoomState (X s.toNNReal ω) h k x
  have ma : Measurable a := by
    have mp : Measurable (fun ω => (X s.toNNReal ω, x)) :=
      ((px.adapted s.toNNReal).mono (F.le s.toNNReal) le_rfl).prodMk measurable_const
    have mz := (zoomJoint h k).comp (f := fun ω => (X s.toNNReal ω, x)) mp
    exact mz
  have ia : Integrable (fun ω => (a ω : Measure ℝ).real univ) P := by
    refine ((ix s hs).1.const_mul (h ^ (-k-1/2))).congr ?_
    filter_upwards with ω
    change _ = (Local20.Window.zoomLaw (X s.toNNReal ω) h k x).real univ
    rw [Local20.Window.zoom_real _ hh _ _ MeasurableSet.univ, preimage_univ]
  have i := field_int ma ia
  have mU := (zoomHeightMeasurable px.predictable h k s x).aestronglyMeasurable
    (μ := P.prod rectangle)
  have e := heightMean mx hh hs (le_refl s) k x
  apply (integrable_prod_iff' mU).mpr
  refine ⟨e.mono fun _ hp => hp.1,?_⟩
  refine ((integrable_prod_iff' i.aestronglyMeasurable).mp i).2.congr ?_
  filter_upwards [e,(Measure.quasiMeasurePreserving_fst (ν := slabSpace)).ae slabPositive]
    with p hp hr
  change (∫ ω, ‖HeatStart.evolve (a ω) p.1 p.2‖ ∂P) =
    ∫ ω, ‖zoomHeight u h k s x ω p‖ ∂P
  have hn (ω : Ω) : 0 ≤ zoomHeight u h k s x ω p := by
    unfold zoomHeight height
    positivity
  simp only [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (HeatStart.nonneg _ _ _)]
  calc
    _ = ∫ ω, P[fun b => zoomHeight u h k s x b p | F s.toNNReal] ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hp.2] with ω hw
      rw [hw,show s + h * p.1 - s = h * p.1 by ring]
      exact heatZoom _ hh hr k x p.2
    _ = _ := integral_condExp (F.le s.toNNReal)

theorem variation_int (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α ν Y v) (ix : massInput P μ X) (iy : massInput P ν Y)
    (hh : 0 < h) (hs : 0 < s) (k x : ℝ) :
    Integrable (Function.uncurry (heatField X Y k h s x)) (P.prod rectangle) := by
  let a : Ω → FiniteMeasure ℝ := fun ω =>
    ⟨(Local20.Window.startAt (X s.toNNReal) (Y s.toNNReal) h k x ω).totalVariation,
      inferInstance⟩
  have ma : Measurable a := ((Local20.Window.start_meas (px.adapted s.toNNReal)
      (py.adapted s.toNNReal) hh k x).1.mono (F.le _) le_rfl).subtype_mk
  have ia := Local20.Window.start_int (F.le s.toNNReal) (px.adapted _) (py.adapted _)
    (ix s hs).1 (iy s hs).1 hh k x
  exact field_int ma ia

/-- The two individual heat estimates do not need a linear comparison, even if one
    initial state vanishes. The sign and rectangle argument follows DF5Windows. -/
theorem two_bounds (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 400*h < l)
    (ix : massInput P μ X) (iy : massInput P ν Y) :
    ∀ᵐ w ∂P, max (P[rawError X Y u v l h k x | F (l-400*h).toNNReal] w) 0 ≤
        heatControl * mixedMoment (startState X k h l x w) ∧
      max (P[rawError X Y u v l h k x | F (l-400*h).toNNReal] w) 0 ≤
        heatControl * mixedMoment (startState Y k h l x w) := by
  have st : (l-400*h).toNNReal ≤ l.toNNReal := Real.toNNReal_mono (by linarith)
  have sp : 0 < l := lt_trans (by positivity) (show 400*h < l from hl)
  let U := differenceField u v k h l x
  let H := heatField X Y k h l x
  have iU : Integrable (Function.uncurry U) (P.prod rectangle) :=
    (height_int px mx ix hh sp k x).sub (height_int py my iy hh sp k x)
  have iH : Integrable (Function.uncurry H) (P.prod rectangle) :=
    variation_int px py ix iy hh sp k x
  have sign := signed_distinct px py mx my hh sp k x
  have sx (w z) : |U w z| ≤ 2 * zoomHeight u h k l x w z + (-1) * U w z := by
    have a : 0 ≤ zoomHeight u h k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v h k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have sy (w z) : |U w z| ≤ 2 * zoomHeight v h k l x w z + 1 * U w z := by
    have a : 0 ≤ zoomHeight u h k l x w z := by unfold zoomHeight height; positivity
    have b : 0 ≤ zoomHeight v h k l x w z := by unfold zoomHeight height; positivity
    unfold U differenceField
    rw [abs_le]
    constructor <;> linarith
  have e : rawError X Y u v l h k x =ᵐ[P]
      (fun w => ∫ z, boxError h x U H w z ∂rectangle) := by
    filter_upwards [(boxErrorIntegrable hh hu x iU iH).prod_right_ae] with w i
    exact (integral_prod (boxError h x U H w) i).symm
  have a := individualRectangle (σ := -1) (by norm_num) st hh hu x (startMeas px k _ _ _)
    iU iH sx sign (earlyHeightMean mx hh hl k x)
  have d := individualRectangle (σ := 1) (by norm_num) st hh hu x (startMeas py k _ _ _)
    iU iH sy sign (earlyHeightMean my hh hl k x)
  filter_upwards [a,d,condExp_congr_ae (m := F (l-400*h).toNNReal) e] with w aw dw eq
  rw [eq]
  exact ⟨max_le aw (mul_nonneg heatControlPos.le (mixedNonneg _)),
    max_le dw (mul_nonneg heatControlPos.le (mixedNonneg _))⟩


end CriticalGeometry.DF5.Original
end
