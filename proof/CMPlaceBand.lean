import CMStableReaderHeat
import DS5Box
import Unified.MildShiftPRM

/-! Place the normalized marked box on the deterministic grid. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}

def put (a : Index) (s h : ℝ≥0) (x : ℝ) (p : Point) : Point :=
  (s + h*p.1,x + Real.sqrt h*p.2.1,markUnit a h*p.2.2)

theorem put_meas (a : Index) (s h : ℝ≥0) (x : ℝ) : Measurable (put a s h x) := by
  unfold put
  fun_prop

theorem put_zero (a : Index) (hh : 0 < h) (x : ℝ) :
    MeasurePreserving (put a 0 h x) (intensity a) (intensity a) := by
  refine ⟨put_meas _ _ _ _,?_⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
  have hm := mark_unit_pos a hh
  have e : put a 0 h x ∘ rescale a h x = id := by
    funext ⟨t,y,z⟩
    simp only [Function.comp_apply,put,rescale,Prod.map_apply,zero_add,
      mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hm.ne',
      add_sub_cancel,id_eq]
  have e' := congrArg (Measure.map (put a 0 h x)) (intensity_map a hh x)
  rw [Measure.map_map (put_meas _ _ _ _) (rescale_meas _ _ _),e,Measure.map_id] at e'
  exact e'.symm

theorem put_origin (a : Index) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    put a 0 h x ⁻¹' (actualBand a 0 hh x hc).carrier = (markBox a (c-1)).carrier := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
  have hm := mark_unit_pos a hh
  ext p
  change (0+h*p.1 ∈ calendar 0 h ∧ x+Real.sqrt h*p.2.1 ∈ location h x ∧
      markUnit a h*p.2.2 / markUnit a h ∈ Icc 1 c) ↔
    (p.1 ∈ timeBox ∧ p.2.1 ∈ spaceBox ∧ p.2.2 ∈ DS5.Marks.band (c-1))
  rw [mul_div_cancel_left₀ _ hm.ne',DS5.Marks.band,add_sub_cancel]
  apply and_congr _ (and_congr _ Iff.rfl)
  · simp only [calendar,mem_Icc,zero_add,timeBox,mem_preimage,← NNReal.coe_le_coe,
      NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith [NNReal.coe_pos.mpr hh]
  · simp only [location,spaceBox,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

end DotCM.Gate
#check @DotCM.Gate.put_meas
#print axioms DotCM.Gate.put_meas
#check @DotCM.Gate.put_zero
#print axioms DotCM.Gate.put_zero
#check @DotCM.Gate.put_origin
#print axioms DotCM.Gate.put_origin
