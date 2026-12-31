import Unified.RenewSets
import SheTheorem.NoiseRefinement
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Filtration ℝ≥0 m} (V : ∀ n : ℕ, WhiteNoise P (G n))

def noiseLp (A : NoiseSet) (n : ℕ) : Lp ℝ 2 P :=
  ((V n).secondMoment A).1.toLp _

theorem noiseLp_norm (A : NoiseSet) (n : ℕ) :
    ‖noiseLp V A n‖ = Real.sqrt (volume.real A.carrier) := by
  have he : ‖noiseLp V A n‖ ^ 2 = volume.real A.carrier := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← ((V n).secondMoment A).2]
    apply integral_congr_ae
    filter_upwards [((V n).secondMoment A).1.coeFn_toLp] with ω hw
    simp [noiseLp,hw,sq]
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

theorem noiseLp_of_ae (A : NoiseSet) {Y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => (V n).value A ω) atTop (𝓝 (Y ω))) :
    CauchySeq (noiseLp V A) := by
  have hid (n : ℕ) : IdentDistrib ((V n).value A) ((V 0).value A) P P := by
    refine ⟨((V n).measurable A).aemeasurable,((V 0).measurable A).aemeasurable,?_⟩
    obtain ⟨v,hv,he⟩ := (V n).marginal A
    obtain ⟨w,hw,hf⟩ := (V 0).marginal A
    rw [he,hf,NNReal.eq (hv.trans hw.symm)]
  have hu := MemLp.uniformIntegrable_of_identDistrib (f := fun n => (V n).value A)
    (j:=0) (by norm_num) (by norm_num) ((V 0).secondMoment A).1 hid
  have hm := hu.memLp_of_ae_tendsto hy (by norm_num)
  have ht := tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => ((V n).secondMoment A).1.aestronglyMeasurable) hm hu.unifIntegrable hy
  apply Tendsto.cauchySeq (x := hm.toLp _)
  apply Lp.tendsto_Lp_of_tendsto_eLpNorm
  exact ht.congr fun n => eLpNorm_congr_ae ((((V n).secondMoment A).1.coeFn_toLp.symm).sub
    (EventuallyEq.rfl : Y =ᵐ[P] Y))

theorem noiseLp_mono {A : ℕ → NoiseSet} {B : NoiseSet}
    (hm : Monotone (fun n => (A n).carrier)) (he : (⋃ n, (A n).carrier) = B.carrier)
    (ha : ∀ n, CauchySeq (noiseLp V (A n))) : CauchySeq (noiseLp V B) := by
  have ht := tendsto_measure_iUnion_atTop (μ:=volume) hm
  rw [he] at ht
  have hx : Tendsto (fun n => Real.sqrt (volume.real B.carrier - volume.real (A n).carrier))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=volume.real B.carrier)).sub
      ((ENNReal.tendsto_toReal B.finiteVolume).comp ht)
    simpa [Measure.real,Function.comp_def] using h.sqrt
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨k,hk⟩ := (hx.eventually (gt_mem_nhds hp)).exists
  have hs : (A k).carrier ⊆ B.carrier := he ▸ subset_iUnion (fun i => (A i).carrier) k
  let C : NoiseSet := ⟨B.carrier \ (A k).carrier,B.measurable.diff (A k).measurable,
    fun p h => B.nonnegTime p h.1,ne_top_of_le_ne_top B.finiteVolume (measure_mono sdiff_subset)⟩
  have hd (n : ℕ) : dist (noiseLp V B n) (noiseLp V (A k) n) < ε / 3 := by
    have hu : noiseLp V B n = noiseLp V (A k) n + noiseLp V C n :=
      (V n).value_union_L2 _ _ _ disjoint_sdiff_right (union_sdiff_cancel hs).symm
    rw [hu,dist_eq_norm,add_sub_cancel_left,noiseLp_norm]
    unfold C
    rw [measureReal_sdiff hs (A k).measurable B.finiteVolume]
    exact hk
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ha k) _ hp
  refine ⟨N,fun i hi j hj => ?_⟩
  calc
    _ ≤ dist (noiseLp V B i) (noiseLp V (A k) i) +
        dist (noiseLp V (A k) i) (noiseLp V (A k) j) +
        dist (noiseLp V (A k) j) (noiseLp V B j) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm _ (noiseLp V B j)]; linarith [hd i, hd j, hN i hi j hj]

theorem value_cauchy
    (hr : ∀ (D : SpatialCell) (s t : ℝ≥0), s ≤ t → ∃ Y : Ω → ℝ,
      ∀ᵐ ω ∂P, Tendsto (fun n => (V n).value (D.rectangle s t) ω) atTop (𝓝 (Y ω)))
    (A : NoiseSet) : CauchySeq (noiseLp V A) := by
  refine noise_induction (fun B => CauchySeq (noiseLp V B)) ?_ ?_ ?_ ?_ ?_ A
  · intro B hB
    have hz : noiseLp V B = fun _ => 0 := by
      funext n
      apply norm_eq_zero.mp
      simp [noiseLp_norm,Measure.real,hB]
    rw [hz]
    exact (tendsto_const_nhds (x := (0 : Lp ℝ 2 P))).cauchySeq
  · intro D s t hst
    obtain ⟨_,hy⟩ := hr D s t hst
    exact noiseLp_of_ae V _ hy
  · intro B C D hd he hb hc
    have h : noiseLp V D = noiseLp V B + noiseLp V C :=
      funext fun n => (V n).value_union_L2 B C D hd he.symm
    rw [h]
    exact hb.add hc
  · intro B C D hd he hb hd'
    have h : noiseLp V C = noiseLp V D - noiseLp V B := by
      funext n
      rw [Pi.sub_apply,show noiseLp V D n = noiseLp V B n + noiseLp V C n from
        (V n).value_union_L2 B C D hd he.symm,add_sub_cancel_left]
    rw [h]
    obtain ⟨_,ht⟩ := cauchySeq_tendsto_of_complete hb
    obtain ⟨_,ht'⟩ := cauchySeq_tendsto_of_complete hd'
    exact (ht'.sub ht).cauchySeq
  · exact fun _ _ hm he ha => noiseLp_mono V hm he ha

theorem value_limit
    (hr : ∀ (D : SpatialCell) (s t : ℝ≥0), s ≤ t → ∃ Y : Ω → ℝ,
      ∀ᵐ ω ∂P, Tendsto (fun n => (V n).value (D.rectangle s t) ω) atTop (𝓝 (Y ω)))
    (A : NoiseSet) : ∃ Y : Ω → ℝ, Measurable Y ∧
      TendstoInMeasure P (fun n => (V n).value A) atTop Y := by
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete (value_cauchy V hr A)
  exact ⟨Y,(Lp.stronglyMeasurable Y).measurable,
    (tendstoInMeasure_of_tendsto_Lp hy).congr (fun n => ((V n).secondMoment A).1.coeFn_toLp)
      EventuallyEq.rfl⟩
end Unified.Shift
#print axioms Unified.Shift.value_cauchy
#print axioms Unified.Shift.value_limit
