import Unified.Theory05.NoiseLimit

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} {δ : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : Fin d → NoiseSet} {s : ℝ≥0}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem empty_value (K : Field Ω) (A : NoiseSet) (ha : A.carrier = ∅) :
    value W K A =ᵐ[P] 0 := by
  have hz : raw W A = 0 := by
    have h := norm_raw W A
    rw [ha,measureReal_empty] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have h := (W.secondMoment A).1.coeFn_toLp
  change ⇑(raw W A) =ᵐ[P] _ at h
  rw [hz] at h
  filter_upwards [h] with ω hw
  simp [value,action,ha,← hw]

theorem prefix_event (sc : Scalar W) (hQ : Q ≪ P)
    (ht : WhiteTests (shifted W B K) B F Q)
    (hb : ∀ i, s = 0 ∨ After s (B i)) (c : Fin d → ℝ)
    {A : Set Ω} (ha : MeasurableSet[F s] A) (n : ℕ) (hn : s ≤ n) :
    (∫ ω in A, phase (∑ i, c i * value W K (prefixSet (B i) n) ω) ∂Q) =
      (Q.real A : ℂ) * normal (gram (fun i => prefixSet (B i) n) c) := by
  have hw (i) : window (B i) s n = prefixSet (B i) n := by
    rcases hb i with h|h
    · rw [h]
    unfold prefixSet window
    congr 1
    ext z
    exact ⟨fun hz => ⟨hz.1,(show ((0:ℝ≥0):ℝ) ≤ (s:ℝ) from NNReal.coe_le_coe.mpr bot_le).trans_lt
      hz.2.1,hz.2.2⟩,fun hz => ⟨hz.1,h _ hz.1,hz.2.2⟩⟩
  have hz (i) : shifted W B K i s =ᵐ[Q] 0 := by
    apply (read_window W hQ sc B i s).trans
    apply Filter.Eventually.filter_mono hQ.ae_le
    apply empty_value W
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    rcases hb i with hs|hs
    · rw [hs] at h
      exact h.2.1.not_ge h.2.2
    exact (hs _ h.1).not_ge h.2.2
  have he := white_event ht c hn ha
  simp_rw [hw] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_all_iff.mpr hz,
    ae_all_iff.mpr fun i => read_window (K := K) W hQ sc B i n] with ω h0 hr
  simp only [h0,hr,Pi.zero_apply,sub_zero,prefixSet]

theorem full_event (sc : Scalar W) (reg : ContinuousEnergy F P)
    (p : PredictableField F K) (l : LocallySquareIntegrable P K)
    (he : Tilt.Ends K δ) (hQ : Q ≪ P)
    (ht : WhiteTests (shifted W B K) B F Q)
    (hb : ∀ i, s = 0 ∨ After s (B i)) (c : Fin d → ℝ)
    {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ ω in A, phase (∑ i, c i * value W K (B i) ω) ∂Q) =
      (Q.real A : ℂ) * normal (gram B c) := by
  obtain ⟨k,hk,hlim⟩ := subsequence W B c
  have hu : Tendsto (fun n => (k n : ℝ≥0)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  let V := value W K
  have hm := measurable W reg p l he
  let Y := fun n ω => phase (∑ i, c i * V (prefixSet (B i) (k n)) ω)
  have hy (n) : Measurable (Y n) := by
    have hc : Continuous phase := by unfold phase; fun_prop
    exact hc.measurable.comp (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hm _))
  have hl : ∀ᵐ ω ∂Q, Tendsto (fun n => Y n ω) atTop (𝓝 (phase (∑ i, c i * V (B i) ω))) := by
    apply Filter.Eventually.filter_mono hQ.ae_le
    filter_upwards [hlim] with ω hω
    have hc : Continuous phase := by unfold phase; fun_prop
    have hl := hω.sub_const (∑ i, c i * action K (B i) ω)
    simp only [Y,V,value,mul_sub,Finset.sum_sub_distrib]
    apply (hc.tendsto _ |>.comp hl).congr'
    filter_upwards [hu.eventually (eventually_ge_atTop δ)] with n hn
    have hd (i) : action K (prefixSet (B i) (k n)) ω = action K (B i) ω :=
      (pairing_window K (B i) (k n) ω).symm.trans (congrFun (action_cap he hn (B i)).symm ω)
    simp only [Function.comp_apply,hd]
  have hleft := tendsto_integral_of_dominated_convergence (μ := Q.restrict A)
    (fun _ => (1:ℝ)) (fun n => (hy n).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (norm_phase _).le) (ae_restrict_of_ae hl)
  have hc : Continuous normal := by unfold normal; fun_prop
  have hright := (hc.tendsto _ |>.comp ((gram_limit B c).comp hk.tendsto_atTop)).const_mul
    (Q.real A : ℂ)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [hu.eventually (eventually_ge_atTop s)] with n hn
  exact (prefix_event W sc hQ ht hb c ha (k n) hn).symm

#print axioms full_event
end Noise
end Theory05.Walsh
