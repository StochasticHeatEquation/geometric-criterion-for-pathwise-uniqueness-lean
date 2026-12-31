import Unified.LinearInputs16.ProjectJoint

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project

variable {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

abbrev SpatialLp (E : Type*) [NormedAddCommGroup E] :=
    Lp E 2 (volume : Measure ℝ)

instance spatialSecondCountable (E : Type*) [NormedAddCommGroup E]
    [SecondCountableTopology E] : SecondCountableTopology (SpatialLp E) := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

def spatialIndices (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] :=
  (Tail.basis_exists (SpatialLp E)).choose

instance spatialIndices_countable :
    Countable (spatialIndices E) :=
  (Tail.basis_exists (SpatialLp E)).choose_spec.1.to_subtype

def spatialBasis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] :
    HilbertBasis (spatialIndices E) ℝ (SpatialLp E) :=
  (Tail.basis_exists (SpatialLp E)).choose_spec.2.some

open Classical in
/-- Set the section to zero on genuinely non-square-integrable
parameters. This avoids adding per-(t,ω) L² hypotheses. -/
def sectionLp (f : Z × ℝ → E) (z : Z) : SpatialLp E :=
  if h : MemLp (fun y => f (z,y)) 2 volume then h.toLp _ else 0

theorem sectionLp_good {f : Z × ℝ → E} {z : Z}
    (hz : MemLp (fun y => f (z,y)) 2 volume) :
    sectionLp f z = hz.toLp _ := by rw [sectionLp,dif_pos hz]

theorem sectionLp_bad {f : Z × ℝ → E} {z : Z}
    (hz : ¬ MemLp (fun y => f (z,y)) 2 volume) :
    sectionLp f z = 0 := by rw [sectionLp,dif_neg hz]

theorem goodSet_meas {f : Z × ℝ → E} (hf : Measurable f) :
    MeasurableSet {z | MemLp (fun y => f (z,y)) 2 (volume : Measure ℝ)} := by
  have hm : Measurable (fun z => ∫⁻ y, ‖f (z,y)‖ₑ ^ 2) :=
    (hf.eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  have he : {z | MemLp (fun y => f (z,y)) 2 (volume : Measure ℝ)} =
      {z | (∫⁻ y, ‖f (z,y)‖ₑ ^ 2) ≠ ∞} := by
    ext z
    simp only [mem_setOf_eq]
    have hz : Measurable (fun y : ℝ => f (z,y)) := hf.comp measurable_prodMk_left
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hz.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,lt_top_iff_ne_top]
  rw [he]
  exact (measurableSet_eq_fun hm measurable_const).compl

set_option maxHeartbeats 1200000 in
theorem sectionLp_meas {f : Z × ℝ → E} (hf : Measurable f) :
    StronglyMeasurable (sectionLp f) := by
  classical
  let b := spatialBasis E
  let S := {z | MemLp (fun y => f (z,y)) 2 (volume : Measure ℝ)}
  have hS : MeasurableSet S := goodSet_meas hf
  have hcoord (i : spatialIndices E) :
      Measurable (fun z => ⟪b i,sectionLp f z⟫) := by
    have hm : Measurable (fun p : Z × ℝ => ⟪b i p.2,f p⟫) :=
      (show Continuous (fun p : E × E => ⟪p.1,p.2⟫) by fun_prop).measurable.comp
        (((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd).prodMk hf)
    have he : (fun z => ⟪b i,sectionLp f z⟫) =
        S.indicator (fun z => ∫ y, ⟪b i y,f (z,y)⟫) := by
      funext z
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, sectionLp_good (show MemLp (fun y => f (z,y)) 2 volume from hz),
          L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(show MemLp (fun y=> f (z,y)) 2 volume from hz).coeFn_toLp] with y hy
        rw [hy]
      · rw [indicator_of_notMem hz, sectionLp_bad (show ¬ MemLp (fun y=> f (z,y)) 2 volume from hz),
          inner_zero_right]
    rw [he]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.indicator hS
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset (spatialIndices E)))
  borelize ↥(SpatialLp E)
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n z => ∑ i ∈ w n, ⟪b i,sectionLp f z⟫ • b i) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun z => ?_)
  · exact (Finset.measurable_fun_sum _ (fun i _ => (hcoord i).smul measurable_const)).stronglyMeasurable
  · simpa only [HilbertBasis.repr_apply_apply, Function.comp_def] using (b.hasSum_repr (sectionLp f z)).comp hw

end Unified.LinearInputs16.Project

#print axioms Unified.LinearInputs16.Project.spatialBasis
#print axioms Unified.LinearInputs16.Project.sectionLp_meas
#print axioms Unified.LinearInputs16.Project.goodSet_meas
