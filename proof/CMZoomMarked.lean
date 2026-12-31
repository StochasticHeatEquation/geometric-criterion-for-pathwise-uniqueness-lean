import CMZoomFixed
import CMZoomWeak

/-! Zoom the actual regularized compensated equation with its marked PRM. -/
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

open Gaussian Stable Zoom.Jump
variable {a : Index}

omit m in
theorem zoom_mark_integrand (b : Fixed a.val) (hT : 0 < T) (hg : γ < 1)
    (x : ℝ) (f : ℝ → ℝ) (u : Paths.Field Ω) :
    let k := powerIndex a.val γ
    back a T x (fun z => markField 1
      (amplitude (zoomFixed b hT k x).scheme γ (field T k x u)) f z.1 z.2) =
      fun z => (T:ℝ)^(-k-1/2) *
        markField 1 (amplitude b.scheme γ u) (pullTest T x f) z.1 z.2 := by
  intro k
  funext ⟨w,t,y,r⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : max (r/markUnit a T) 0 = (T:ℝ)^(-(3/(2*a.val))) * max r 0 := by
    rw [mark_factor a hT,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  simp only [back,rescale,Prod.map_apply,markField,Real.rpow_one,zoom_amplitude,hm,
    mul_div_cancel₀ _ hT.ne',mul_div_cancel₀ _ hs.ne',add_sub_cancel,pullTest]
  have c : ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) :=
    multiplier hT a hg
  rw [←c]
  simp only [div_eq_inv_mul]
  ring

variable [F.IsRightContinuous] [F.IsComplete P] {D : MarkedPRM a P F}

set_option maxHeartbeats 2100000 in
theorem zoom_marked_path {b : Fixed a.val} (hT : 0 < T) (x : ℝ)
    (sol : MarkedPath D b.scheme γ μ X u) :
    let k := powerIndex a.val γ
    MarkedPath (scaledPRM D hT x) (zoomFixed b hT k x).scheme γ (focus T k x μ)
      (process T k x X) (field T k x u) := by
  intro k
  have p := zoom_weak hT k x sol.data
  refine ⟨sol.range,p,?_⟩
  intro f hf
  obtain ⟨_,I,hI,h⟩ := sol.equation _ (isTest hT x hf)
  have j := integral_change hT (zoom_mark_integrand (a:=a) b hT sol.range.2 x f u) hI
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,_,j,?_⟩
  filter_upwards [h] with w hw
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  dsimp only [k]
  ring

end DotCM.Mix
#check @DotCM.Mix.zoom_mark_integrand
#print axioms DotCM.Mix.zoom_mark_integrand
#check @DotCM.Mix.zoom_marked_path
#print axioms DotCM.Mix.zoom_marked_path
