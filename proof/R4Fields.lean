import R4Density
import R4Amplitude

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Classical
open DotCMCompact.SignedMild
variable {A : Set Ω}

def selected (A : Set Ω) (X Y : Paths.Process Ω) : Paths.Process Ω :=
  fun t ω => if ω ∈ A then excess (X t ω) (Y t ω) else 0

def field (A : Set Ω) (u v : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => A.indicator (fun w => diff u v t w y) ω

def coeff (A : Set Ω) (b : Strong.Fixed a) (γ : ℝ) (u v : Paths.Field Ω) :=
  Tail.mask A (slopeTerm b γ u v)

theorem pred_past (hA : MeasurableSet[F 0] A) :
    MeasurableSet[F.predictable.prod (borel ℝ)]
      {p : (ℝ≥0 × Ω) × ℝ | p.1.2 ∈ A} := by
  have h : MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | p.2 ∈ A} := by
    have he : {p : ℝ≥0 × Ω | p.2 ∈ A} = ({⊥} ×ˢ A) ∪ (Ioi (0:ℝ≥0) ×ˢ A) := by
      ext ⟨t,ω⟩
      rcases (show 0 ≤ t from bot_le).eq_or_lt with ht | ht
      · subst t; simp
      · simp [ht,ht.ne']
    rw [he]
    exact (measurableSet_predictable_singleton_bot_prod (𝓕:=F) hA).union
      (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=0) hA)
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact measurable_fst h

theorem field_pred (hA : MeasurableSet[F 0] A) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (field A u v) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => diff u v p.1.1 p.1.2 p.2) :=
    diff_pred hu hv
  exact hm.indicator (pred_past hA)

theorem coeff_pred (b : Strong.Fixed a) (γ : ℝ) (hA : MeasurableSet[F 0] A)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Tail.Pred F (coeff A b γ u v) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => slopeTerm b γ u v p.1.1 p.1.2 p.2) :=
    slope_pred b γ hu hv
  exact hm.indicator (pred_past hA)

theorem field_square (hA : MeasurableSet[F 0] A)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) {ω : Ω}
    (h : MemLp (realD (realField v) ω) 2 (slab 0 1)) :
    MemLp (realD (realField (field A u v)) ω) 2 (slab 0 1) := by
  have hp := field_pred hA hu hv
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => field A u v p.1.1 p.1.2 p.2) :=
    Measurable.mono hp (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hf : Measurable (realD (realField (field A u v)) ω) :=
    NNReal.continuous_coe.measurable.comp
      (hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const (a := ω))).prodMk measurable_snd))
  refine h.mono' hf.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [realD,realField,Real.norm_eq_abs,NNReal.abs_eq]
  by_cases ha : ω ∈ A
  · simp only [field,indicator_of_mem ha,diff]
    exact NNReal.coe_le_coe.mpr tsub_le_self
  simp [field,ha]

end DotCM.Fields
#check @DotCM.Fields.pred_past
#print axioms DotCM.Fields.pred_past
#check @DotCM.Fields.field_pred
#print axioms DotCM.Fields.field_pred
#check @DotCM.Fields.coeff_pred
#print axioms DotCM.Fields.coeff_pred
#check @DotCM.Fields.field_square
#print axioms DotCM.Fields.field_square
