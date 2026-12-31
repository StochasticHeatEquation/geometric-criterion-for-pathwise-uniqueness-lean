import Unified.Local17.ShortMoment
import Actual.Before

/- Only the elementary changes of variable are needed from Local17.
   Source 710c9d1, ScaledProbe.lean lines 12-41 and GaussianPaths.lean
   lines 29-50, replayed here under an isolated namespace. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

namespace Affine
open Unified.Local17.Physical (FM focus)
theorem affineVolume {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (volume : Measure ℝ).map (fun z => (z-x)/r) = ENNReal.ofReal r • volume := by
  let f := fun z : ℝ => z-x
  let g := fun z : ℝ => z*r⁻¹
  have eq : (fun z => (z-x)/r) = g ∘ f := by ext z; exact div_eq_mul_inv _ _
  rw [eq,← Measure.map_map (show Measurable g by unfold g; fun_prop)
    (show Measurable f by unfold f; fun_prop)]
  rw [show (volume : Measure ℝ).map f = volume from (measurePreserving_sub_right volume x).map_eq,
    Real.map_volume_mul_right (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem affineMapDensityMeas {r : ℝ} (hr : 0 < r) (x : ℝ) {f : ℝ → ℝ≥0} (mf : Measurable f) :
    (Paths.densityMeasure f).map (fun z => (z-x)/r) =
      ENNReal.ofReal r • Paths.densityMeasure (fun z => f (z*r+x)) := by
  let g := fun z : ℝ => (z-x)/r
  have mg : Measurable g := by unfold g; fun_prop
  let H := fun z : ℝ => (f (z*r+x) : ℝ≥0∞)
  have mh : Measurable H := by unfold H; fun_prop
  have e : (Paths.densityMeasure f).map g = (volume.map g).withDensity H := by
    ext B hb
    rw [Measure.map_apply mg hb,Paths.densityMeasure,withDensity_apply _ (mg hb),
      withDensity_apply _ hb,← lintegral_indicator hb,lintegral_map (mh.indicator hb) mg,
      ← lintegral_indicator (mg hb)]
    apply lintegral_congr
    intro z
    by_cases h : g z ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ g ⁻¹' B from h)]
      simp [H,g,div_mul_cancel₀ _ hr.ne']
    rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ g ⁻¹' B from h)]
  exact e.trans (by rw [show (volume : Measure ℝ).map g = _ from affineVolume hr x,
    withDensity_smul_measure]; rfl)

variable {T : ℝ≥0}

theorem focus_density (hT : 0 < T) (k x : ℝ) {μ : FM} {f : ℝ → ℝ≥0}
    (mf : Measurable f) (e : (μ : Measure ℝ) = Paths.densityMeasure f) :
    (focus T k x μ : Measure ℝ) = Paths.densityMeasure
      (fun z => ((T:ℝ)^(-k)).toNNReal * f (x+Real.sqrt T*z)) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  change ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt T) = _
  rw [e,affineMapDensityMeas hs x mf,smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  have fac : (T:ℝ)^(-k-1/2) * Real.sqrt T = (T:ℝ)^(-k) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,sub_add_cancel]
  let g := fun z : ℝ => f (z*Real.sqrt T+x)
  have mg : Measurable g := by unfold g; fun_prop
  have eq : (fun z : ℝ => ((((T:ℝ)^(-k)).toNNReal * f (x+Real.sqrt T*z) : ℝ≥0) : ℝ≥0∞)) =
      ENNReal.ofReal ((T:ℝ)^(-k)) • (fun z => (g z : ℝ≥0∞)) := by
    funext z
    rw [ENNReal.coe_mul,
      Pi.smul_apply,smul_eq_mul,add_comm x,mul_comm (Real.sqrt T)]
    rfl
  unfold Paths.densityMeasure
  rw [fac,eq,withDensity_smul _ mg.coe_nnreal_ennreal]

end Affine
end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.Affine.focus_density
