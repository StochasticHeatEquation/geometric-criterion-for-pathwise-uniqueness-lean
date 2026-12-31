import Unified.Theory05.TiltedConvolutionKernel
import Unified.Theory05.TiltedConvolutionField

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal
namespace Convolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ → ℝ} {γ N : ℝ} {δ T : ℝ≥0}

def term (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (A : ℝ → ℝ)
    (N : ℝ) (δ : ℝ≥0) (ω : Ω) :=
  Vector.product (Tail.window 0 T (integrand T γ u)) (kernel A u γ N δ) ω

omit m in
theorem source_eq (ht : T ≤ δ) (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (ω : Ω) :
    source T (force A u N δ T ω) = (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)).indicator
      (fun q => Real.sqrt 2 • term T γ u A N δ ω q) := by
  funext q
  by_cases hq : q.1 ∈ Ioc (0:ℝ) T
  · have hv : q.1.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr hq.1,Real.toNNReal_le_iff_le_coe.mpr hq.2⟩
    rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) from hq)]
    simp only [source,force,hq,true_and,term,Vector.product,Tail.window,ite_eq_left hv,
      readAt,integrand,smul_smul]
    rw [← Walsh.drift A u γ N δ _ ⟨hv.1,hv.2.trans ht⟩]
    congr 1
    ring
  simp [source,force,hq]

theorem correction (ht : T ≤ δ) (hT : (T:ℝ) ≤ 1) (ha : Continuous A)
    (hu : Paths.PredictableField F.predictable u) {ω : Ω}
    (hl : MemLp (force A u N δ T ω) 2 volume)
    (hi : Integrable (term T γ u A N δ ω) (slab T)) :
    Real.sqrt 2 • (∫ q, term T γ u A N δ ω q ∂slab T) =
      Local16.Volterra.op hT (hl.toLp _) := by
  have hm : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 (T:ℝ)) :=
    measurableSet_Ioc.preimage measurable_fst
  have he : slab T = (volume : Measure (ℝ × ℝ)).restrict
      (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)) := spaceTime_eq T
  have hh : Integrable (source T (force A u N δ T ω)) volume := by
    rw [source_eq ht,integrable_indicator_iff hm,IntegrableOn,← he]
    exact hi.smul (Real.sqrt 2)
  have hz (q : ℝ × ℝ) (hn : ¬ 0 < q.1) : force A u N δ T ω q = 0 := by
    simp [force,mem_Ioc,hn]
  rw [← integral_op hT (force_meas ha.measurable hu N δ T ω) hz hl hh,
    source_eq ht,integral_indicator hm,← he,integral_smul]

end Convolution
end Theory05.Walsh.Shift
