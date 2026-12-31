import Unified.Theory05.NoiseIdentify
import Unified.Theory05.NoiseFuture
import Unified.Theory05.ControlLaw

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} {δ : ℝ≥0}

def action (K : Field Ω) (A : NoiseSet) (ω : Ω) :=
  ∫ z in A.carrier, readAt K ω z

def value (K : Field Ω) (A : NoiseSet) (ω : Ω) := W.value A ω - action K A ω

omit m in
theorem pairing_window (K : Field Ω) (A : NoiseSet) (t : ℝ≥0) (ω : Ω) :
    cov (mask A) K t ω = action K (window A 0 t) ω := by
  have he : cov (mask A) K t ω = ∫ z in A.carrier, readAt K ω z ∂slab t := by
    rw [cov,← integral_indicator A.measurable]
    apply integral_congr_ae
    filter_upwards [read_mask A t ω] with z h
    rw [h]
    by_cases hz : z ∈ A.carrier <;> simp [hz]
  rw [he,slab_eq,Measure.restrict_restrict A.measurable,action]
  congr 2
  ext z
  simp [window]

omit m in
theorem action_eq (A : NoiseSet) (t : ℝ≥0)
    (h : ∀ z ∈ A.carrier, (t:ℝ) < z.1 → ∀ ω, readAt K ω z = 0) :
    action K A = cov (mask A) K t := by
  funext ω
  rw [pairing_window,action,action,← integral_indicator A.measurable,
    ← integral_indicator (window A 0 t).measurable]
  apply integral_congr_ae
  filter_upwards [positive_time] with z hz
  by_cases ha : z ∈ A.carrier
  · have ht := lt_of_le_of_ne (A.nonnegTime z ha) (Ne.symm hz)
    by_cases he : z.1 ≤ (t:ℝ)
    · simp [window,ha,he,ht]
    simp [window,ha,he,h z ha (lt_of_not_ge he) ω]
  simp [window,ha]

omit m in
theorem action_cap (he : Tilt.Ends K δ) {t : ℝ≥0} (ht : δ ≤ t) (A : NoiseSet) :
    action K A = cov (mask A) K t := by
  apply action_eq
  intro z _ hz ω
  apply he
  exact ht.trans_lt (lt_of_not_ge (mt Real.toNNReal_le_iff_le_coe.mp hz.not_ge))

omit [F.IsRightContinuous] in
theorem measurable (reg : ContinuousEnergy F P) (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (he : Tilt.Ends K δ) (A : NoiseSet) :
    Measurable (value W K A) := by
  unfold value
  rw [action_cap he le_rfl]
  exact (W.measurable A).sub
    (((cov_regular reg (mask_pred F A) p (mask_local F P A) l).1 δ).mono (F.le δ) le_rfl)

omit [F.IsRightContinuous] in
theorem past (reg : ContinuousEnergy F P) (p : PredictableField F K)
    (l : LocallySquareIntegrable P K) (t : ℝ≥0) (A : NoiseSet)
    (ha : ∀ z ∈ A.carrier, z.1 ≤ (t:ℝ)) : Measurable[F t] (value W K A) := by
  unfold value
  rw [action_eq (K := K) A t (fun z h hz => False.elim (hz.not_ge (ha z h)))]
  exact (W.past t A ha).sub ((cov_regular reg (mask_pred F A) p (mask_local F P A) l).1 t)

omit m in
theorem stop_mask (A : NoiseSet) (t : ℝ≥0) :
    stopField (fun _ : Ω => (t:WithTop ℝ≥0)) (mask A) = mask (window A 0 t) := by
  funext s ω y
  have hm : ((s:ℝ),y) ∈ (window A 0 t).carrier ↔ ((s:ℝ),y) ∈ A.carrier ∧ 0 < s ∧ s ≤ t := by
    simp [window]
  unfold stopField mask
  simp only [WithTop.coe_le_coe]
  by_cases h : 0 < s ∧ s ≤ t
  · rw [ite_eq_left h]
    by_cases ha : ((s:ℝ),y) ∈ A.carrier
    · rw [indicator_of_mem ha,indicator_of_mem (hm.mpr ⟨ha,h⟩)]
    rw [indicator_of_notMem ha,indicator_of_notMem (fun hh => ha (hm.mp hh).1)]
  rw [ite_eq_right h,indicator_of_notMem (fun hh => h (hm.mp hh).2)]

theorem mask_value (sc : Scalar W) (A : NoiseSet) (t : ℝ≥0) :
    localIntegral W (mask_pred F A) (mask_local F P A) t =ᵐ[P] W.value (window A 0 t) := by
  have hs := isStoppingTime_const F t
  have hg : Global P (stopField (fun _ : Ω => (t:WithTop ℝ≥0)) (mask A)) := by
    rw [stop_mask]
    exact global_mask P _
  have hw := sc.agree (mask_pred F A) (mask_local F P A) hs hg t
  have he : integralUpTo W ((mask_pred F A).stopField hs) hg t = obs W (window A 0 t) := by
    unfold integralUpTo obs
    congr 1
    rw [stop_mask]
    funext s ω y
    unfold timeWindow
    split
    · rfl
    next h =>
      have hm : ((s:ℝ),y) ∉ (window A 0 t).carrier := by
        intro hh
        apply h
        simpa [mem_Ioc] using hh.2
      unfold mask
      rw [indicator_of_notMem hm]
  rw [he,identify] at hw
  refine EventuallyEq.trans ?_ (hw.trans (W.secondMoment (window A 0 t)).1.coeFn_toLp)
  exact ae_of_all _ fun ω => by rw [stoppedProcess_eq_of_le (by exact le_rfl)]

theorem read_window {Q : Measure Ω} (hQ : Q ≪ P) (sc : Scalar W)
    (B : Fin d → NoiseSet) (i : Fin d) (t : ℝ≥0) :
    shifted W B K i t =ᵐ[Q] value W K (window (B i) 0 t) := by
  apply Filter.Eventually.filter_mono hQ.ae_le
  filter_upwards [mask_value W sc (B i) t] with ω h
  simp only [value,shifted,observations,sample,h,pairing_window]

#print axioms read_window
end Noise
end Theory05.Walsh
