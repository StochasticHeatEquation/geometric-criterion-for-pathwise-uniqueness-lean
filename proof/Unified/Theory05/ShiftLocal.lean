import Unified.Theory05.ShiftPair

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]


omit [IsProbabilityMeasure P] in
theorem stop_local (lh : LocallySquareIntegrable P H) (τ : Ω → WithTop ℝ≥0) :
    LocallySquareIntegrable P (stopField τ H) := by
  intro t
  filter_upwards [lh t] with ω h
  refine ne_top_of_le_ne_top h ?_
  unfold pathEnergy spatialEnergy
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro x
  unfold stopField
  split <;> simp

omit m in
theorem stop_cov {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω} (ht : (t:WithTop ℝ≥0) ≤ τ ω) :
    cov (stopField τ H) K t ω = cov H K t ω := by
  rw [cov,cov,slab_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  have hp : 0 < z.1.toNNReal := Real.toNNReal_pos.mpr hz.1.1
  have hl : (z.1.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
    (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hz.1.2)).trans ht
  have hem : 0 < z.1.toNNReal ∧ (z.1.toNNReal : WithTop ℝ≥0) ≤ τ ω := ⟨hp,hl⟩
  simp only [readAt,stopField,ite_eq_left hem]

variable [F.IsRightContinuous] [F.IsComplete P] [F.IsComplete Q]
  (W : WhiteNoise P F) (V : WhiteNoise Q F)

theorem stopped (hQ : Q ≪ P) (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (ph : PredictableField F H) (lh : LocallySquareIntegrable P H)
    (lq : LocallySquareIntegrable Q H) (n : ℕ) (t : ℝ≥0) :
    stoppedProcess (localIntegral W ph lh) (energyStop H n) t =ᵐ[Q]
      fun ω => stoppedProcess (localIntegral V ph lq) (energyStop H n) t ω +
        cov (stopField (energyStop H n) H) K t ω := by
  have h := global_shift W V hQ hv pk lk (ph.stopField (ph.isStoppingTime_energyStop n))
    (stop_local lh _) (ph.memLp_energyStop n) (ph.memLp_energyStop n) (ph.memLp_energyStop n) t
  filter_upwards [((localIntegral_spec W ph lh).1.2 n t).filter_mono hQ.ae_le,
    (localIntegral_spec V ph lq).1.2 n t,h] with ω a b c
  exact a.trans (eq_sub_iff_add_eq.mp (b.trans c)).symm

end Shift

variable {Q : Measure Ω} {H K : Field Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [F.IsRightContinuous] [F.IsComplete P] [F.IsComplete Q]
  (W : WhiteNoise P F) (V : WhiteNoise Q F)

/-- One exceptional set for the entire time axis. The same stopping times
are used in both integrals, including when the likelihood is unbounded. -/
theorem local_shift (reg : ContinuousEnergy F P) (hQ : Q ≪ P) (hv : V.value = Noise.value W K)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K)
    (ph : PredictableField F H) (lh : LocallySquareIntegrable P H) :
    let lq : LocallySquareIntegrable Q H := fun t => (lh t).filter_mono hQ.ae_le
    IsLocalizingSequence F (energyStop H) P ∧ IsLocalizingSequence F (energyStop H) Q ∧
    ∀ᵐ ω ∂Q, Continuous (fun t => cov H K t ω) ∧ ∀ t,
      Integrable (fun z => readAt H ω z * readAt K ω z) (slab t) ∧
      localIntegral W ph lh t ω = localIntegral V ph lq t ω + cov H K t ω := by
  intro lq
  have hseq := lq.isLocalizingSequence ph
  refine ⟨lh.isLocalizingSequence ph,hseq,?_⟩
  filter_upwards [hseq.tendsto_top,((cov_regular reg ph pk lh lk).2).filter_mono hQ.ae_le,
    (Shift.integrable_paths ph pk lh lk).filter_mono hQ.ae_le,
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
      Shift.stopped W V hQ hv pk lk ph lh lq n (TopologicalSpace.denseSeq ℝ≥0 i)]
    with ω hω hc hi h
  have he : (fun t => localIntegral W ph lh t ω) =
      fun t => localIntegral V ph lq t ω + cov H K t ω := by
    apply (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
      ((localIntegral_spec W ph lh).1.1 ω) (((localIntegral_spec V ph lq).1.1 ω).add hc)
    funext i
    let t := TopologicalSpace.denseSeq ℝ≥0 i
    obtain ⟨n,hn⟩ := (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have hh := h n i
    rw [stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le,Shift.stop_cov hn.le] at hh
    exact hh
  exact ⟨hc,fun t => ⟨hi t,congrFun he t⟩⟩

#print axioms local_shift
end Theory05.Walsh
