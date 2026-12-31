import Unified.ResolveKernelBase

/-! Moments embed the weakly compact space of cube laws. Evaluation on
closed sets is measurable by decreasing continuous approximations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
namespace Decode



abbrev Seq := List ProbeIndex → ℝ

def encode (μ : ProbabilityMeasure Box) : Seq := fun i => ∫ x, monomial i x ∂(μ : Measure Box)

theorem closed : IsClosedEmbedding encode := by
  refine Continuous.isClosedEmbedding (continuous_pi fun i =>
    ProbabilityMeasure.continuous_integral_of_compactSpace (monomial i)) ?_
  intro μ ν he
  exact Subtype.ext (cube_ext (P:=(μ : Measure Box)) (Q:=(ν : Measure Box)) fun l => congrFun he l)

def restore : Seq → Measure Box :=
  Function.extend encode (fun μ => (μ : Measure Box)) (fun _ => Measure.dirac (code 0))

theorem restore_spec (μ : ProbabilityMeasure Box) : restore (encode μ) = (μ : Measure Box) :=
  closed.injective.extend_apply _ _ μ

instance (z : Seq) : IsProbabilityMeasure (restore z) := by
  by_cases hz : ∃ μ, encode μ = z
  · obtain ⟨μ,rfl⟩ := hz
    rw [restore_spec]
    infer_instance
  · simp only [restore,Function.extend, dite_eq_right hz]
    infer_instance

theorem measurable_restore : Measurable restore := by
  let : MeasurableSpace (ProbabilityMeasure Box) := borel _
  let : BorelSpace (ProbabilityMeasure Box) := ⟨rfl⟩
  apply closed.measurableEmbedding.measurable_extend _ measurable_const
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro s hs
  let : MetricSpace Box := TopologicalSpace.metrizableSpaceMetric Box
  have hd (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  refine measurable_of_tendsto_metrizable
    (fun n => (ProbabilityMeasure.continuous_lintegral_continuousMap
      (thickenedIndicator (hd n) s)).measurable) ?_
  exact tendsto_pi_nhds.mpr fun μ => tendsto_lintegral_thickenedIndicator_of_isClosed
    (μ : Measure Box) hs hd tendsto_one_div_add_atTop_nhds_zero_nat

def law (d : List ProbeIndex → State → ℝ) (hm : ∀ i, Measurable (d i)) :
    Kernel State Box :=
  ⟨fun x => restore (fun i => d i x),measurable_restore.comp (measurable_pi_iff.mpr hm)⟩

instance (d : List ProbeIndex → State → ℝ) (hm : ∀ i, Measurable (d i)) :
    IsMarkovKernel (law d hm) := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (restore (fun i => d i x)))⟩

end Decode
end Unified.Resolve
#print axioms Unified.Resolve.Decode.measurable_restore
