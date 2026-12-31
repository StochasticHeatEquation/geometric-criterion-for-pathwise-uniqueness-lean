import R5Area
import R5Cell
import R5Factor
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

set_option maxHeartbeats 500000
open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open SHEClosed.Actual.Limit (Plane)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData whiteRecord)
variable {ξ : ℝ} {h : ℝ≥0} {φ : ℝ → ℝ}

theorem active_mul (hc : 0 ≤ a) (hξ : 0 ≤ ξ) {r : ℝ} (hr : 0 ≤ r) :
    Gate.active (a*ξ) γ (a*r) = a^γ * Gate.active ξ γ r := by
  unfold Gate.active
  rw [← mul_add,Real.mul_rpow hc (add_nonneg hr hξ),Real.mul_rpow hc hξ,mul_sub]

def probe (ξ γ : ℝ) (Y : Paths.Process Ω) (φ : ℝ → ℝ) (ω : Ω) (p : Plane) :=
  tested ξ γ Y φ p.1.toNNReal ω p.2

theorem probe_meas {K : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F K) (ω : Ω) :
    Measurable (fun z : Plane => K z.1.toNNReal ω z.2) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => K p.1.1 p.1.2 p.2) :=
    Measurable.mono hp (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact hm.comp (show Measurable (fun z : Plane => ((z.1.toNNReal,ω),z.2)) by fun_prop)

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) {w : WhiteData → ℝ}
theorem probe_change (hh : 0 < h) (k x : ℝ) (hξ : 0 ≤ ξ) (γ : ℝ)
    (Y : Paths.Process Ω) (φ : ℝ → ℝ) (ω : Ω) (hw : 0 < w (whiteRecord W ω))
    (t : ℝ≥0) {p : Plane} (hp : p ∈ normalized) :
    4 * Gate.active ((h:ℝ)^(-k)*ξ) γ (atZoom W w h k x Y (ω,stamp p)) * block 0 t φ (stamp p) =
      (4 * ((h:ℝ)^(-k))^γ) *
        ((untilTime (h*t)).indicator (probe ξ γ Y (Zoom.pullTest h x φ) ω) (dil h x p)) := by
  have ht : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
  have hr := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
  have hm : dil h x p ∈ untilTime (h*t) ↔ p.1.toNNReal ∈ Ioc 0 t := by
    change (0 < (h:ℝ)*p.1 ∧ (h:ℝ)*p.1 ≤ ((h*t:ℝ≥0):ℝ)) ↔ 0 < p.1.toNNReal ∧ p.1.toNNReal ≤ t
    rw [NNReal.coe_mul,mul_le_mul_iff_right₀ (NNReal.coe_pos.mpr hh),Real.toNNReal_le_iff_le_coe]
    simp [mul_pos (NNReal.coe_pos.mpr hh) ht,Real.toNNReal_pos.mpr ht]
  simp only [atZoom,ite_eq_left hw,stamp,active_mul (γ:=γ) (by positivity : 0 ≤ (h:ℝ)^(-k)) hξ (NNReal.coe_nonneg _),block]
  by_cases hu : p.1.toNNReal ∈ Ioc 0 t
  · rw [indicator_of_mem hu,indicator_of_mem (hm.mpr hu)]
    have ef : Zoom.pullTest h x φ (p.2 * Real.sqrt h + x) = φ p.2 := by
      simp only [Zoom.pullTest,add_sub_cancel_right,mul_comm p.2,inv_mul_cancel_left₀ hr.ne']
    have ey : p.2 * Real.sqrt h + x = x + Real.sqrt h * p.2 := by ring
    simp only [probe,tested,Couple.testField,Couple.shifted,indicator_of_mem (mem_univ _),
      dil,Prod.map_fst,Prod.map_snd,Zoom.time_coe h ht.le,ef]
    rw [ey,max_eq_right (NNReal.coe_nonneg _)]
    unfold Gate.active
    ring
  rw [indicator_of_notMem hu,indicator_of_notMem (mt hm.mp hu),mul_zero,mul_zero]

end DotCM.Fields
#check @DotCM.Fields.active_mul
#print axioms DotCM.Fields.active_mul
#check @DotCM.Fields.probe_meas
#print axioms DotCM.Fields.probe_meas
#check @DotCM.Fields.probe_change
#print axioms DotCM.Fields.probe_change
