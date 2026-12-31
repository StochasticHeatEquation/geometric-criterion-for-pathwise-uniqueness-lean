import R5ObsZoom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian Unified.Mild
open SHEClosed.Actual.Limit (Plane)
variable {h : ℝ≥0}

def dil (h : ℝ≥0) (x : ℝ) : Plane → Plane :=
  Prod.map (fun t => (h:ℝ)*t) (fun y => y*Real.sqrt h+x)

theorem dil_map (hh : 0 < h) (x : ℝ) :
    MeasurePreserving (dil h x) volume (Zoom.weight h • volume) := by
  have ht := NNReal.coe_pos.mpr hh
  refine ⟨Measurable.prodMap (by fun_prop) (by fun_prop),?_⟩
  rw [dil,Measure.volume_eq_prod,← Measure.map_prod_map _ _ (by fun_prop)
    (by fun_prop),Real.map_volume_mul_left ht.ne',abs_of_pos (inv_pos.mpr ht),
    Rescale.reverseVolume (Real.sqrt_pos.mpr ht) x,Measure.prod_smul_right,Measure.prod_smul_left,
    smul_smul,Zoom.weight,mul_comm (ENNReal.ofReal (Real.sqrt h)⁻¹)]

def boxCut (s : ℝ≥0) (hh : 0 < h) (x : ℝ) : NoiseSet :=
  atCut (physical s h x) (physical_bounds s hh x).2.1

theorem dil_box (s : ℝ≥0) (hh : 0 < h) (x : ℝ) :
    dil h x ⁻¹' (boxCut s hh x).carrier = normalized := by
  have ht := NNReal.coe_pos.mpr hh
  have hr := Real.sqrt_pos.mpr ht
  ext z
  simp only [dil,boxCut,atCut,physical,normalized,forward,mem_preimage,mem_prod,
    Prod.map_fst,Prod.map_snd,Prod.fst_add,Prod.snd_add,zero_add,mem_Icc]
  rw [← show (h:ℝ) * (1/4) ≤ h * z.1 ↔ 1/4 ≤ z.1 from mul_le_mul_iff_right₀ ht,
      ← show (h:ℝ) * z.1 ≤ h * (1/2) ↔ z.1 ≤ 1/2 from mul_le_mul_iff_right₀ ht,
      ← show (-1/4)*Real.sqrt h ≤ z.2*Real.sqrt h ↔ -1/4 ≤ z.2 from mul_le_mul_iff_left₀ hr,
      ← show z.2*Real.sqrt h ≤ (1/4)*Real.sqrt h ↔ z.2 ≤ 1/4 from mul_le_mul_iff_left₀ hr]
  constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩ <;> constructor <;> constructor <;> linarith

end DotCM.Fields
#check @DotCM.Fields.dil_map
#print axioms DotCM.Fields.dil_map
#check @DotCM.Fields.dil_box
#print axioms DotCM.Fields.dil_box
