import Unified.DotTakeover.B31.HistoryJointDensity

/-! Exact correspondence between the countable measurable event and the
original left-density equality, followed by transfer to the given joint
conditional law. No stochastic integral or solution property is assumed
under the conditional law. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.Decode
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

variable {U : Type*} [MeasurableSpace U]

private theorem densityRead_slice_meas (e : Space) (s : ℝ) :
    Measurable (densityRead e s) := by
  exact Measurable.of_uncurry_left (f := fun p : Space × ℝ => densityRead p.1 p.2)
    meas_densityRead (x := (e,s))

private theorem densityMass_eq (e : Space) (s : ℝ) :
    Paths.densityMeasure (densityRead e s) univ = densityMass e s := by
  rw [Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rfl

private theorem densityTest_eq (e : Space) (s : ℝ) (j : Resolve.ProbeIndex) :
    (∫ y, Resolve.probe j y ∂Paths.densityMeasure (densityRead e s)) = densityTest e s j := by
  rw [Paths.densityMeasure,integral_withDensity_eq_integral_smul (densityRead_slice_meas e s)]
  rfl

theorem leftMatches_iff {z : JointTape U} (hz : IsCadlag z.1) {s : ℝ} (hs : 0 < s) :
    leftMatches z s ↔
      (z.1.leftLim s.toNNReal : Measure ℝ) = Paths.densityMeasure (densityRead z.2.1 s) := by
  constructor
  · intro h
    let ν : FiniteMeasure ℝ :=
      ⟨Paths.densityMeasure (densityRead z.2.1 s),⟨by
        rw [densityMass_eq]
        exact lt_top_iff_ne_top.mpr h.1⟩⟩
    have he : z.1.leftLim s.toNNReal = ν := by
      apply Resolve.Decode.code_inj
      funext j
      apply Subtype.ext
      change Real.exp (-Gaussian.pair (z.1.leftLim s.toNNReal) (Resolve.probe j)) =
        Real.exp (-Gaussian.pair ν (Resolve.probe j))
      have hpair : Gaussian.pair ν (Resolve.probe j) = densityTest z.2.1 s j :=
        densityTest_eq _ _ _
      rw [← leftRead_eq hz hs j,hpair,h.2 j]
    exact congrArg FiniteMeasure.toMeasure he
  · intro h
    refine ⟨?_,?_⟩
    · rw [← densityMass_eq,← h]
      exact measure_ne_top _ _
    intro j
    rw [leftRead_eq hz hs j]
    change (∫ y, Resolve.probe j y ∂(z.1.leftLim s.toNNReal : Measure ℝ)) = _
    rw [h,densityTest_eq]

theorem jointLeftDensityEvent_ae_iff (z : JointTape U) :
    z ∈ jointLeftDensityEvent U ↔
      ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), leftMatches z s := by
  have he : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) (n:ℝ) := by
    ext s
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun hs => ⟨(exists_nat_ge s).choose,hs,(exists_nat_ge s).choose_spec⟩,
      fun ⟨_,hs,_⟩ => hs⟩
  rw [he,ae_restrict_iUnion_iff]
  change (∀ n : ℕ, (∫⁻ s in Ioc (0:ℝ) (n:ℝ), mismatch (z,s)) = 0) ↔ _
  have hm : Measurable (fun s : ℝ => mismatch (z,s)) :=
    meas_mismatch.comp (measurable_const.prodMk measurable_id)
  simp only [lintegral_eq_zero_iff hm]
  constructor <;> intro h n
  · filter_upwards [h n] with s hs
    by_contra hbad
    simpa [mismatch,hbad] using hs
  · filter_upwards [h n] with s hs
    simp [mismatch,hs]

theorem jointLeftDensityEvent_iff {z : JointTape U} (hz : IsCadlag z.1) :
    z ∈ jointLeftDensityEvent U ↔
      ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
        (z.1.leftLim s.toNNReal : Measure ℝ) = Paths.densityMeasure (densityRead z.2.1 s) := by
  rw [jointLeftDensityEvent_ae_iff]
  constructor <;> intro h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,h] with s hs hm
    exact (leftMatches_iff hz hs).mp hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,h] with s hs hm
    exact (leftMatches_iff hz hs).mpr hm


end SHEUnified.Group11.Fibre.Decode
#print axioms SHEUnified.Group11.Fibre.Decode.jointLeftDensityEvent_iff
