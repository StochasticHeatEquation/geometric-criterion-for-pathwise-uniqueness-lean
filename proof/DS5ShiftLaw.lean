import DS5Marks
import Mathlib.MeasureTheory.Group.Measure

/-! Change of the mark law under the strict lower-half edit.
    The output endpoint 1 is excluded from the image pointwise.
    These are restrictions of the original unnormalised intensity. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable
open scoped ENNReal
namespace DS5.Marks
variable (a : Index) {ε : ℝ} {s : Set ℝ}

def slice (a : Index) (ε : ℝ) (s : Set ℝ) :=
  (marks a).restrict (cdf a ε ⁻¹' s ∩ band ε)

theorem slice_image (he : 0 < ε) (ms : MeasurableSet s) (hs : s ⊆ Icc (0:ℝ) 1) :
    (slice a ε s).map (cdf a ε) =
      (marks a (band ε)).toNNReal • volume.restrict s := by
  unfold slice
  rw [← Measure.restrict_restrict (cdf_meas a ε ms),
    ← Measure.restrict_map (cdf_meas a ε) ms,cdf_law a he,
    Measure.restrict_smul,Measure.restrict_restrict ms,inter_eq_self_of_subset_left hs]

theorem recover_slice (he : 0 < ε) (ms : MeasurableSet s) :
    ((slice a ε s).map (cdf a ε)).map (quantile a ε) = slice a ε s := by
  rw [Measure.map_map (quantile_meas a ε) (cdf_meas a ε)]
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  unfold slice
  filter_upwards [ae_restrict_mem ((cdf_meas a ε ms).inter
    (show MeasurableSet (band ε) from measurableSet_Icc))] with x hx
  exact quantile_cdf a he hx.2.1

theorem half_shift :
    (volume.restrict (Ico (0:ℝ) (1/2))).map (fun t => t + 1/2) =
      volume.restrict (Ico (1/2:ℝ) 1) := by
  have hm : Measurable (fun t : ℝ => t + 1/2) := measurable_id.add measurable_const
  have eq : (fun t : ℝ => t + 1/2) ⁻¹' Ico (1/2:ℝ) 1 = Ico 0 (1/2) := by
    ext t
    simp only [mem_preimage,mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have h := Measure.restrict_map (μ:=(volume : Measure ℝ)) hm
    (show MeasurableSet (Ico (1/2:ℝ) 1) from measurableSet_Ico)
  rw [eq,map_add_right_eq_self] at h
  exact h.symm

theorem raised_law (he : 0 < ε) :
    ((marks a).restrict {z | z ∈ band ε ∧ cdf a ε z < 1/2}).map (raiseMark a ε) =
      slice a ε (Ico (1/2) 1) := by
  have lo : Ico (0:ℝ) (1/2) ⊆ Icc 0 1 :=
    fun _ h => ⟨h.1,h.2.le.trans (by norm_num)⟩
  have hi : Ico (1/2:ℝ) 1 ⊆ Icc 0 1 :=
    fun _ h => ⟨le_trans (by norm_num) h.1,h.2.le⟩
  have e : {z | z ∈ band ε ∧ cdf a ε z < 1/2} = cdf a ε ⁻¹' Ico 0 (1/2) ∩ band ε := by
    ext z
    exact ⟨fun h => ⟨⟨(cdf_bounds a he h.1).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [e]
  let f := fun t : ℝ => t + 1/2
  have mf : Measurable f := measurable_id.add measurable_const
  have h : ((slice a ε (Ico 0 (1/2))).map (cdf a ε)).map f =
      (slice a ε (Ico (1/2) 1)).map (cdf a ε) := by
    rw [slice_image a he measurableSet_Ico lo,slice_image a he measurableSet_Ico hi,
      Measure.map_smul _ mf.aemeasurable,show (volume.restrict (Ico (0:ℝ) (1/2))).map f =
        volume.restrict (Ico (1/2:ℝ) 1) from half_shift]
  have k := congrArg (fun M : Measure ℝ => M.map (quantile a ε)) h
  rw [recover_slice a he measurableSet_Ico,Measure.map_map mf (cdf_meas a ε),
    Measure.map_map (quantile_meas a ε) (mf.comp (cdf_meas a ε))] at k
  exact k

theorem raised_dominated (he : 0 < ε) :
    ((marks a).restrict {z | z ∈ band ε ∧ cdf a ε z < 1/2}).map (raiseMark a ε) ≤
      (marks a).restrict (band ε) := by
  rw [raised_law a he]
  exact Measure.restrict_mono inter_subset_right le_rfl

#print axioms slice_image
#print axioms recover_slice
#print axioms half_shift
#print axioms raised_law
#print axioms raised_dominated
end DS5.Marks
