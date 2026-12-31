import Unified.CoupleWhiteCodeSets

/-! A countable observation map for white noise. Monotone unions converge
in L² by the Gaussian covariance formula. The L² subspace of functions
measurable up to null sets for the observation map is closed. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

def whiteCode (ω : Ω) (i : WhiteIndex) : ℝ := W.value (whiteRect i) ω

theorem measurable_whiteCode : Measurable (whiteCode W) :=
  measurable_pi_iff.mpr fun i => W.measurable (whiteRect i)

theorem whiteCode_le : MeasurableSpace.comap (whiteCode W) inferInstance ≤ whiteInput W :=
  by
    apply measurable_iff_comap_le.mp
    have hu (i : WhiteIndex) := whiteInput_value W (whiteRect i)
    let : MeasurableSpace Ω := whiteInput W
    exact measurable_pi_iff.mpr hu

namespace WhiteCode

def obs (A : NoiseSet) : Lp ℝ 2 P := ((W.secondMoment A).1).toLp _

theorem norm_obs (A : NoiseSet) : ‖obs W A‖ = Real.sqrt (volume.real A.carrier) :=
  Shift.noiseLp_norm (G:=fun _ => F) (fun _ => W) A 0

theorem mono_limit {A : ℕ → NoiseSet} {B : NoiseSet}
    (hm : Monotone (fun n => (A n).carrier)) (he : (⋃ n, (A n).carrier) = B.carrier) :
    Tendsto (fun n => obs W (A n)) atTop (𝓝 (obs W B)) := by
  have ht := tendsto_measure_iUnion_atTop (μ:=volume) hm
  rw [he] at ht
  have hx : Tendsto (fun n => Real.sqrt (volume.real B.carrier - volume.real (A n).carrier))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=volume.real B.carrier)).sub
      ((ENNReal.tendsto_toReal B.finiteVolume).comp ht)
    simpa [Measure.real,Function.comp_def] using h.sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply hx.congr
  intro n
  have hs : (A n).carrier ⊆ B.carrier := he ▸ subset_iUnion (fun i => (A i).carrier) n
  let C : NoiseSet := ⟨B.carrier \ (A n).carrier,B.measurable.diff (A n).measurable,
    fun p h => B.nonnegTime p h.1,ne_top_of_le_ne_top B.finiteVolume (measure_mono sdiff_subset)⟩
  have hd : obs W B = obs W (A n) + obs W C :=
    W.value_union_L2 _ _ _ disjoint_sdiff_right (union_sdiff_cancel hs).symm
  rw [dist_comm,hd,dist_eq_norm,add_sub_cancel_left,norm_obs]
  unfold C
  rw [measureReal_sdiff hs (A n).measurable B.finiteVolume]

theorem generate {D : MeasurableSpace Ω} (hd : D ≤ m)
    (hr : ∀ i, Measurable[D] (W.value (whiteRect i))) (A : NoiseSet) :
    AEStronglyMeasurable[D] (W.value A) P := by
  let : MeasurableSpace Ω := m
  refine WhiteCode.induction (fun B => AEStronglyMeasurable[D] (W.value B) P)
    ?_ ?_ ?_ ?_ ?_ A
  · intro B hB
    have hz : obs W B = 0 := norm_eq_zero.mp (by simp [norm_obs,Measure.real,hB])
    have he : (obs W B : Ω → ℝ) =ᵐ[P] W.value B := (W.secondMoment B).1.coeFn_toLp
    rw [hz] at he
    exact (aestronglyMeasurable_const (b:=(0:ℝ))).congr ((Lp.coeFn_zero ℝ 2 P).symm.trans he)
  · intro i
    exact ⟨_,(hr i).stronglyMeasurable,EventuallyEq.rfl⟩
  · intro B C E hdj he hB hC
    exact (hB.add hC).congr ((W.value_union_ae B C E hdj he.symm).mono fun _ h => h.symm)
  · intro B C E hdj he hB hE
    apply (hE.sub hB).congr
    filter_upwards [W.value_union_ae B C E hdj he.symm] with ω hω
    rw [Pi.sub_apply,hω,add_sub_cancel_left]
  intro B C hm he hB
  have hv : AEStronglyMeasurable[D] (obs W C) P := by
    apply (isClosed_aestronglyMeasurable (μ:=P) (F:=ℝ) (p:=2) hd).mem_of_tendsto
      (mono_limit W hm he)
    exact Eventually.of_forall fun n => (hB n).congr (W.secondMoment _).1.coeFn_toLp.symm
  exact hv.congr (W.secondMoment C).1.coeFn_toLp

end WhiteCode

theorem whiteCode_value (A : NoiseSet) :
    AEStronglyMeasurable[MeasurableSpace.comap (whiteCode W) inferInstance] (W.value A) P := by
  refine WhiteCode.generate W (measurable_whiteCode W).comap_le (fun i => ?_) A
  have hm : Measurable[MeasurableSpace.comap (whiteCode W) inferInstance] (whiteCode W) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (X:=fun _ : WhiteIndex => ℝ) i).comp hm

theorem whiteInput_le_augment :
    whiteInput W ≤ augment P (MeasurableSpace.comap (whiteCode W) inferInstance) := by
  refine sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_)
    (MeasurableSpace.generateFrom_le ?_)
  · intro S hs
    have hv := whiteCode_value W A
    refine ⟨_,hv.stronglyMeasurable_mk.measurable hs,?_⟩
    filter_upwards [hv.ae_eq_mk] with ω hω
    simp [hω]
  · intro S hs
    refine ⟨∅,@MeasurableSet.empty _ (MeasurableSpace.comap (whiteCode W) inferInstance),?_⟩
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ S by simpa [ae_iff] using (show P S = 0 from hs)] with ω hω
    exact iff_of_false hω (notMem_empty _)

theorem whiteCode_complete (A : Set Ω) (hA : MeasurableSet[whiteInput W] A) :
    ∃ B : Set Ω, MeasurableSet[MeasurableSpace.comap (whiteCode W) inferInstance] B ∧ A =ᵐ[P] B :=
  whiteInput_le_augment W A hA

theorem whiteInput_eq_augment :
    whiteInput W = augment P (MeasurableSpace.comap (whiteCode W) inferInstance) := by
  refine le_antisymm (whiteInput_le_augment W) ?_
  rintro S ⟨T,hT,he⟩
  rw [← symmDiff_symmDiff_cancel_left T S]
  exact (whiteCode_le W T hT).symmDiff
    (whiteInput_null W (measure_symmDiff_eq_zero_iff.mpr he.symm))

end Unified.Couple
