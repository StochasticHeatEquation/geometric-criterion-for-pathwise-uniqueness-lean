import Unified.Local17.ZoomGrid

/-! Transfer of the L² predictable integral by the elementary approximation
of the original field. The product Jacobian is finite for every T > 0. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Shift.Transport (μ)
open Filter Topology
variable [IsProbabilityMeasure P] {x c : ℝ}
    {G H : ℝ≥0 → Ω → ℝ → ℝ}

def weight (T : ℝ≥0) := ENNReal.ofReal (T:ℝ)⁻¹ * ENNReal.ofReal (Real.sqrt T)⁻¹

theorem weight_finite (T : ℝ≥0) : weight T ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem spaceTime_map (P : Measure Ω) [IsProbabilityMeasure P] (hT : 0 < T) (x : ℝ) :
    MeasurePreserving (spaceTime T x) (μ P) (weight T • μ P) := by
  have ht := NNReal.coe_pos.mpr hT
  refine ⟨Measurable.prodMap (by fun_prop) (Measurable.prodMap measurable_id (by fun_prop)),?_⟩
  rw [spaceTime,μ,← Measure.map_prod_map _ _ (by fun_prop)
    (Measurable.prodMap measurable_id (by fun_prop)),← Measure.map_prod_map _ _ measurable_id
    (by fun_prop),Measure.map_id,Real.map_volume_mul_left ht.ne',abs_of_pos (inv_pos.mpr ht),
    Rescale.reverseVolume (Real.sqrt_pos.mpr ht) x,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.prod_smul_left,smul_smul,weight,mul_comm (ENNReal.ofReal (Real.sqrt T)⁻¹)]

omit m in
theorem extend (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z)) :
    zeroExtendField G = c • (zeroExtendField H ∘ spaceTime T x) := by
  funext ⟨s,w,z⟩
  simp only [zeroExtendField,spaceTime,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Prod.map_apply,id_eq,mul_nonneg_iff_of_pos_left (NNReal.coe_pos.mpr hT)]
  split
  · rename_i hs
    rw [e,time_coe T hs,mul_comm z,add_comm x]
  · rw [mul_zero]

theorem mem_zoom (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (hi : MemLp (zeroExtendField H) 2 (μ P)) : MemLp (zeroExtendField G) 2 (μ P) := by
  rw [extend hT e]
  exact ((hi.smul_measure (weight_finite T)).comp_measurePreserving
    (spaceTime_map P hT x)).const_smul c

theorem zoom_limit (hT : 0 < T)
    {f g : ℝ × Ω × ℝ → ℝ} (he : g = c • (f ∘ spaceTime T x))
    (hi : MemLp f 2 (μ P)) (hj : MemLp g 2 (μ P))
    (a : ℕ → GridRep P F) (ha : Tendsto (fun n => (a n).field) atTop (𝓝 (hi.toLp f))) :
    Tendsto (fun n => (grid hT x c (a n)).field) atTop (𝓝 (hj.toLp g)) := by
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => (a n).grid.field_memLp (a n).data) f hi).mp ha
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => (grid hT x c (a n)).grid.field_memLp (grid hT x c (a n)).data) g hj).mpr
  have hf : weight T ^ ((1 / (2:ℝ≥0∞)).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (weight_finite T)
  have lim := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.const_mul hlim (Or.inr hf)) (Or.inr (show ‖c‖ₑ ≠ ∞ by finiteness))
  simp only [mul_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  have hm := ((a n).grid.field_memLp (a n).data).sub hi
  dsimp only
  rw [grid_field,he,← smul_sub,show
    (a n).grid.productField (a n).data ∘ spaceTime T x - f ∘ spaceTime T x =
      ((a n).grid.productField (a n).data - f) ∘ spaceTime T x from rfl,
    eLpNorm_const_smul,eLpNorm_comp_measurePreserving
      (hm.aestronglyMeasurable.smul_measure _) (spaceTime_map P hT x),
    eLpNorm_smul_measure_of_ne_top (by simp) _ _ hm.aestronglyMeasurable,smul_eq_mul]

theorem predictable_zoom (W : WhiteNoise P F) (hT : 0 < T)
    (e : ∀ t w z, G t w z = c * H (T*t) w (x+Real.sqrt T*z))
    (h : PredictableField F H) (hi : MemLp (zeroExtendField H) 2 (μ P))
    (j : PredictableField (changed F hT) G) (hj : MemLp (zeroExtendField G) 2 (μ P)) :
    predictableIntegral (noise W hT x) j hj = (factor T * c) • predictableIntegral W h hi := by
  have hz : hi.toLp _ ∈ closure (range (GridRep.field (P := P) (F := F))) := h.mem_closure hi
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose a hA using hz
  have ht : Tendsto (fun n => (a n).field) atTop (𝓝 (hi.toLp _)) := by simpa only [hA] using hlim
  have hy := Shift.WhiteTransport.grid_limit (noise W hT x) (j.mem_closure hj)
    (a:=fun n => grid hT x c (a n)) (zoom_limit hT (extend hT e) hi hj a ht)
  have hx := Shift.WhiteTransport.grid_limit W (h.mem_closure hi) ht
  simp only [grid_value] at hy
  exact tendsto_nhds_unique hy (tendsto_const_nhds.smul hx)

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.weight
#print axioms Unified.Local17.Zoom.weight
#check Unified.Local17.Zoom.weight_finite
#print axioms Unified.Local17.Zoom.weight_finite
#check Unified.Local17.Zoom.spaceTime_map
#print axioms Unified.Local17.Zoom.spaceTime_map
#check Unified.Local17.Zoom.extend
#print axioms Unified.Local17.Zoom.extend
#check Unified.Local17.Zoom.mem_zoom
#print axioms Unified.Local17.Zoom.mem_zoom
#check Unified.Local17.Zoom.zoom_limit
#print axioms Unified.Local17.Zoom.zoom_limit
#check Unified.Local17.Zoom.predictable_zoom
#print axioms Unified.Local17.Zoom.predictable_zoom
