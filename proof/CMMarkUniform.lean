import CMMarkRank

/-! Push the restricted stable intensity to its mass times Lebesgue
measure on [0,1]. Pulling this identity back recovers the full band. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def flat (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (massUnit a c) • (volume.restrict (Icc 0 1))

theorem band_mass (hz : 1 ≤ z) :
    marks a (Icc 1 z) = ENNReal.ofReal (massUnit a z) := by
  have : NullSingletonClass (marks a) := by unfold marks;infer_instance
  rw [measure_congr Ioc_ae_eq_Icc.symm,mark_interval a hz]

theorem band_slice (hc : 1 < c) (hu : u ∈ Icc 0 1) :
    marks a (Icc 1 (unrank a c u)) = ENNReal.ofReal (massUnit a c) * ENNReal.ofReal u := by
  rw [band_mass a (unrank_in a hc hu).1,← ENNReal.ofReal_mul (mass_pos a hc).le]
  congr 1
  have h := rank_after a hc hu.2
  rw [rank,div_eq_iff (width_pos a hc).ne'] at h
  unfold massUnit
  rw [h]
  ring

theorem rank_uniform (hc : 1 < c) :
    MeasurePreserving (rank a c) ((marks a).restrict (Icc 1 c)) (flat a c) := by
  have : IsFiniteMeasure ((marks a).restrict (Icc 1 c)) := isFiniteMeasure_restrict.mpr
    (by rw [band_mass a hc.le]; finiteness)
  refine ⟨rank_meas a c, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply (rank_meas a c) measurableSet_Iic,
    Measure.restrict_apply (rank_meas a c measurableSet_Iic),flat,smul_apply,
    smul_eq_mul,Measure.restrict_apply measurableSet_Iic]
  by_cases ht : t < 0
  · have e : rank a c ⁻¹' Iic t ∩ Icc 1 c = ∅ :=
      eq_empty_of_forall_notMem fun z hz =>
        (not_le.mpr ht) ((rank_in a hc hz.2).1.trans hz.1)
    have e' : Iic t ∩ Icc 0 1 = ∅ :=
      eq_empty_of_forall_notMem fun z hz => (not_le.mpr ht) (hz.2.1.trans hz.1)
    simp [e,e']
  by_cases h1 : 1 ≤ t
  · have e : Icc 1 c ⊆ rank a c ⁻¹' Iic t := fun z hz => (rank_in a hc hz).2.trans h1
    have e' : Icc 0 1 ⊆ Iic t := fun z hz => hz.2.trans h1
    rw [inter_eq_self_of_subset_right e,inter_eq_self_of_subset_right e',band_mass a hc.le,
      Real.volume_Icc];simp
  have hu : t ∈ Icc (0:ℝ) 1 := ⟨not_lt.mp ht,(not_le.mp h1).le⟩
  have e : rank a c ⁻¹' Iic t ∩ Icc 1 c = Icc 1 (unrank a c t) := by
    ext z
    have h0 : unrank a c t ∈ Ioi 0 := unrank_pos a hc hu.2
    constructor
    · rintro ⟨hz,hzc⟩
      refine ⟨hzc.1,((rank_inc a hc).le_iff_le
        (show z ∈ Ioi 0 from zero_lt_one.trans_le hzc.1) h0).mp ?_⟩
      rw [rank_after a hc hu.2]
      exact hz
    · intro hz
      refine ⟨?_,hz.1,hz.2.trans (unrank_in a hc hu).2⟩
      exact ((rank_inc a hc).monotoneOn
        (show z ∈ Ioi 0 from zero_lt_one.trans_le hz.1) h0 hz.2).trans_eq (rank_after a hc hu.2)
  have e' : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext z
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu.2⟩⟩
  rw [e,e',band_slice a hc hu,Real.volume_Icc,sub_zero]

theorem uniform_unrank (hc : 1 < c) :
    MeasurePreserving (unrank a c) (flat a c) ((marks a).restrict (Icc 1 c)) := by
  refine ⟨unrank_meas a c,?_⟩
  rw [← (rank_uniform a hc).map_eq,Measure.map_map (unrank_meas a c) (rank_meas a c)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact unrank_after a hc (zero_lt_one.trans_le hz.1)

end DotCM.Gate
#check @DotCM.Gate.band_mass
#print axioms DotCM.Gate.band_mass
#check @DotCM.Gate.band_slice
#print axioms DotCM.Gate.band_slice
#check @DotCM.Gate.rank_uniform
#print axioms DotCM.Gate.rank_uniform
#check @DotCM.Gate.uniform_unrank
#print axioms DotCM.Gate.uniform_unrank
