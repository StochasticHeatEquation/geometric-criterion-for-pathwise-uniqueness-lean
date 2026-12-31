import CMZoomFixed
import CMZoomWeak

/-! Zoom the actual regularized Walsh equation without changing its noise. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open Unified.Local17 Zoom
open Physical (focus powerIndex FM)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {T : ℝ≥0} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω}

open Gaussian TopologicalSpace

omit m in
theorem zoom_white_integrand (b : Fixed 2) (hT : 0 < T) (k γ x : ℝ)
    (f : ℝ → ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    integrand 1 (amplitude (zoomFixed b hT k x).scheme γ (field T k x u))
      (fun p => f p.2) t ω y =
      ((T:ℝ)^(-k))^γ * integrand 1 (amplitude b.scheme γ u)
        (fun p => pullTest T x f p.2) (T*t) ω (x+Real.sqrt T*y) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simp only [integrand,Real.rpow_one,zoom_amplitude,pullTest,add_sub_cancel_left,
    inv_mul_cancel_left₀ hs.ne']
  ring

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

set_option maxHeartbeats 2100000 in
theorem zoom_white_path {b : Fixed 2} (hT : 0 < T) (x : ℝ)
    (sol : WhitePath W b.scheme γ μ X u) :
    let k := powerIndex 2 γ
    WhitePath (noise W hT x) (zoomFixed b hT k x).scheme γ (focus T k x μ)
      (process T k x X) (field T k x u) := by
  intro k
  have path := zoom_weak hT k x sol.data
  refine ⟨sol.range,path,?_⟩
  intro f hf
  let H := integrand 1 (amplitude b.scheme γ u) (fun p => pullTest T x f p.2)
  let d := zoomFixed b hT k x
  let G := integrand 1 (amplitude d.scheme γ (field T k x u)) (fun p => f p.2)
  have hf' := isTest hT x hf
  have p : PredictableField F H := predictable_integrand
    (amplitude_pred _ _ sol.data.predictable) 1 (hf'.1.continuous.measurable.comp measurable_snd)
  have v : PredictableField (changed F hT) G := predictable_integrand
    (amplitude_pred _ _ path.predictable) 1 (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,a⟩ := sol.equation _ hf'
  have e := zoom_white_integrand b hT k γ x f u
  have j : LocallySquareIntegrable P G := local_energy hT e l
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  have walsh (t : ℝ≥0) := local_zoom W hT e p l v j t
  simp_rw [coefficient hT sol.range.2 k rfl] at walsh
  filter_upwards [a,ae_all_iff.mpr fun n => walsh (denseSeq ℝ≥0 n)] with w hw he
  have eq : ∀ t, localIntegral (noise W hT x) v j t w =
        (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (noise W hT x) v j).1.1 w)
      (continuous_const.mul (((localIntegral_spec W p l).1.1 w).comp
        (continuous_const.mul continuous_id))) (funext he))
  intro t
  obtain ⟨_,_,hi,hid⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,process,pair_change hT k x _ mf,pair_change hT k x _ mf,hid]
  ring

end DotCM.Mix
#check @DotCM.Mix.zoom_white_integrand
#print axioms DotCM.Mix.zoom_white_integrand
#check @DotCM.Mix.zoom_white_path
#print axioms DotCM.Mix.zoom_white_path
