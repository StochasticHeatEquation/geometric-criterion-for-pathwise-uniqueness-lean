import Unified.Local17.JumpPull

/-! Local cost, including small and large marks, is transported exactly.
Produce the new compensated integral starting from the old one alone. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


variable {a : Index} {x : ℝ} {g f : Ω × Point → ℝ}

theorem mark_factor (a : Index) (hT : 0 < T) (z : ℝ) :
    z / markUnit a T = (T:ℝ)^(-(3/(2*a.val))) * z := by
  rw [markUnit,Real.rpow_neg (NNReal.coe_pos.mpr hT).le,div_eq_inv_mul]

theorem eval_driver [IsProbabilityMeasure P] (D : MarkedPRM a P F) (hT : 0 < T) (x : ℝ)
    (w : Ω) {A : Set Point} (hA : MeasurableSet A) :
    (scaledPRM D hT x).N w A = D.N w (rescale a T x ⁻¹' A) :=
  Measure.map_apply (rescale_meas _ _ _) hA

theorem forward_pred (hT : 0 < T) (hp : MarkedPredictable F (back a T x g)) :
    MarkedPredictable (changed F hT) g := by
  let φ := Prod.map (fun y : ℝ => x+Real.sqrt T*y) (fun z : ℝ => markUnit a T*z)
  have mφ : Measurable φ := Measurable.prodMap (by fun_prop) (by fun_prop)
  unfold MarkedPredictable at hp ⊢
  have p := hp.comp ((predictable F hT).prodMap mφ)
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simpa only [Function.comp_def,back,rescale,φ,Prod.map,mul_div_cancel_left₀ _ hT.ne',
    add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne',
    mul_div_cancel_left₀ _ (mark_unit_pos a hT).ne'] using p

theorem spent_change (hT : 0 < T) (a : Index) (x : ℝ)
    (p : MarkedPredictable (changed F hT) g) (w : Ω) (t : ℝ≥0) :
    spent a g w t = spent a (back a T x g) w (T*t) := by
  have mf : Measurable (fun q : Point => Stable.cost (g (w,q))) :=
    cost_cont.measurable.comp (p.measurable.comp (measurable_const.prodMk measurable_id))
  have e : rescale a T x ⁻¹' {q : Point | q.1 ≤ t} = {q : Point | q.1 ≤ T*t} := by
    ext q
    exact div_le_iff₀' hT
  have b := setLIntegral_map (μ:=intensity a)
    (show MeasurableSet {q : Point | q.1 ≤ t} from measurableSet_le measurable_fst measurable_const)
    mf (rescale_meas a T x)
  rw [intensity_map a hT,e] at b
  exact b

theorem cost_change (hT : 0 < T) (p : MarkedPredictable (changed F hT) g)
    (h : LocalCost a P (back a T x g)) : LocalCost a P g := by
  intro t
  filter_upwards [h (T*t)] with w hw
  rwa [spent_change hT a x p w t]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}

theorem push_integral (hT : 0 < T) (hi : Compensated D (back a T x g) I) :
    Compensated (scaledPRM D hT x) g (fun t => I (T*t)) := by
  have p := forward_pred hT hi.predictable
  have l := cost_change hT p hi.localCost
  obtain ⟨J,hj,_⟩ := ((scaledPRM D hT x).exists_compensated_iff p).mpr l
  refine (hj.isIntegral.congr_path ?_).compensated p l
  filter_upwards [compensated_scale hT hi hj] with w hw
  intro t
  simpa only [mul_div_cancel_left₀ _ hT.ne'] using (hw (T*t)).symm

theorem integral_change (hT : 0 < T) {c : ℝ}
    (e : back a T x g = fun z => c * f z) (hi : Compensated D f I) :
    Compensated (scaledPRM D hT x) g (fun t w => c * I (T*t) w) := by
  have h : Compensated D (back a T x g) (fun t w => c * I t w) := by
    rw [e]
    exact hi.mul c
  exact push_integral hT h

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.mark_factor
#print axioms Unified.Local17.Zoom.Jump.mark_factor
#check Unified.Local17.Zoom.Jump.eval_driver
#print axioms Unified.Local17.Zoom.Jump.eval_driver
#check Unified.Local17.Zoom.Jump.forward_pred
#print axioms Unified.Local17.Zoom.Jump.forward_pred
#check Unified.Local17.Zoom.Jump.spent_change
#print axioms Unified.Local17.Zoom.Jump.spent_change
#check Unified.Local17.Zoom.Jump.cost_change
#print axioms Unified.Local17.Zoom.Jump.cost_change
#check Unified.Local17.Zoom.Jump.push_integral
#print axioms Unified.Local17.Zoom.Jump.push_integral
#check Unified.Local17.Zoom.Jump.integral_change
#print axioms Unified.Local17.Zoom.Jump.integral_change
