import Actual.Layers
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable ProbabilityTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}

variable {ι : Stable.Index} {k : ℕ}

def window (L : Layer ι k) (T : ℝ≥0) (s : Set ℝ) (hm : MeasurableSet s)
    (hf : volume s ≠ ∞) : Window ι where
  carrier := Ioc 0 T ×ˢ s ×ˢ L.S
  measurable := measurableSet_Ioc.prod (hm.prod L.measurable)
  finite := by
    rw [intensity_rectangle]
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top hf L.finite)
    refine ne_top_of_le_ne_top ?_ (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet)
    refine ne_top_of_le_ne_top (b:=volume (Ioc 0 (T:ℝ))) ?_ (measure_mono ?_)
    · simp [Real.volume_Ioc]
    · rintro _ ⟨s,hs,rfl⟩
      simpa using hs

def active (L : Layer ι k) (T : ℝ≥0) : Window ι :=
  window L T (Icc (-(k:ℝ)) (k:ℝ)) measurableSet_Icc (by simp [Real.volume_Icc])

theorem area (L : Layer ι k) (μ : Measure Point) (T : ℝ≥0) :
    select L μ (region k T) = μ (active L T).carrier := by
  have hs : MeasurableSet (region k T) :=
    (measurable_fst measurableSet_Ioc).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd)) measurable_const)
  rw [select,Measure.map_apply (relabel_meas L) hs,Measure.restrict_apply (relabel_meas L hs)]
  congr 1
  ext p
  simp [active,window,markSet,relabel,region,abs_le,and_assoc]

theorem boxes_of_finite (L : Layer ι k) (μ : Measure Point) [SFinite μ]
    (h : ∀ n : ℕ, μ (active L n).carrier ≠ ∞) : Boxes k (select L μ) := by
  refine ⟨by unfold select;infer_instance,?_,?_⟩
  · intro T
    obtain ⟨n,hn⟩ := exists_nat_ge T
    rw [area]
    exact ne_top_of_le_ne_top (h n) (measure_mono (prod_mono
      (Ioc_subset_Ioc_right hn) Subset.rfl))
  · apply (ae_map_iff (relabel_meas L).aemeasurable
      (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)).mpr
    filter_upwards [ae_restrict_mem (markSet_meas L)] with p hp
    exact (L.limits _ hp.2.2).2

variable [IsProbabilityMeasure P] (D : MarkedPRM ι P F)

theorem boxes (L : Layer ι k) :
    (∀ᵐ ω ∂P, Boxes k (select L (D.N ω))) ∧ Boxes k (select L (intensity ι)) := by
  refine ⟨?_,boxes_of_finite L _ (fun n => (active L n).finite)⟩
  filter_upwards [D.sigmaFinite_ae,ae_all_iff.mpr (fun n : ℕ =>
    MarkedPRM.CountProof.N_fin D (active L n))] with ω hω hf
  exact boxes_of_finite L _ hf

/-- An arbitrary finite observed set has an exact original driver window. -/
def pullWindow (L : Layer ι k) (s : Set Point) (hs : MeasurableSet s)
    (hf : select L (intensity ι) s ≠ ∞) : Window ι where
  carrier := relabel L ⁻¹' s ∩ markSet L
  measurable := (relabel_meas L hs).inter (markSet_meas L)
  finite := by
    rwa [select,Measure.map_apply (relabel_meas L) hs,Measure.restrict_apply (relabel_meas L hs)] at hf

theorem counts (L : Layer ι k) (s : Set Point) (hs : MeasurableSet s)
    (hf : select L (intensity ι) s ≠ ∞) :
    (∀ᵐ ω ∂P, select L (D.N ω) s = (D.count (pullWindow L s hs hf) ω : ℝ≥0∞)) ∧
      P.map (D.count (pullWindow L s hs hf)) = poissonMeasure (select L (intensity ι) s).toNNReal := by
  have eq (μ : Measure Point) : select L μ s = μ (pullWindow L s hs hf).carrier := by
    rw [select,Measure.map_apply (relabel_meas L) hs,Measure.restrict_apply (relabel_meas L hs)]
    rfl
  constructor
  · simp_rw [eq]
    exact D.version _
  · rw [D.law]
    exact congrArg (fun x : ℝ≥0∞ => poissonMeasure x.toNNReal) (eq _).symm
end SHEClosed.Actual.Limit
