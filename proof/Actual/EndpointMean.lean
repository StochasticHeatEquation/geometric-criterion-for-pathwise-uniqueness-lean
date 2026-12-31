import Actual.EndpointNoise
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {T : ℝ≥0}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {M : ℝ≥0 → Ω → ℝ}

theorem white_mean (hp : PredictableField F H) (hi : LocallySquareIntegrable P H)
    (he : (∫⁻ ω, Tail.clock 2 0 T H ω ∂P) ≠ ∞)
    (hj : ∀ᵐ ω ∂P, M T ω = Real.sqrt 2 * localIntegral W hp hi T ω) :
    (∫ ω, M T ω ∂P) = 0 := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => T
  have hs : IsStoppingTime F τ := isStoppingTime_const _ _
  have hm := (hp.stopField hs).measurable_zeroExtend
  have hf : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume)) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine ⟨(hm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [(hp.stopField hs).totalEnergy_eq]
    refine lt_of_eq_of_lt ?_ he.lt_top
    apply lintegral_congr
    intro ω
    rw [Tail.clock,NNReal.coe_zero,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases ht : s ∈ Ioc (0:ℝ) T
    · have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr ht.1
      have hs'' := WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2)
      rw [indicator_of_mem ht]
      apply lintegral_congr
      intro y
      simp only [zeroExtendField,ht.1.le,ite_true,stopField,τ,hs',hs'',and_self,eNorm_pow]
      norm_cast
    · rw [indicator_of_notMem ht]
      have hs' : ¬ (0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ T) :=
        fun h => ht ⟨Real.toNNReal_pos.mp h.1,Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp h.2)⟩
      simp only [zeroExtendField,stopField,τ,ite_eq_right hs']
      simp
  have h0 := integralUpTo_setIntegral_sub W (hp.stopField hs) hf (show 0 ≤ T from bot_le)
    (A:=univ) MeasurableSet.univ
  rw [setIntegral_univ,integralUpTo_zero,sub_zero] at h0
  have ha := Gaussian.localIntegral_agrees_stop W hp hi hs hf T
  have heq : M T =ᵐ[P] fun ω => Real.sqrt 2 * integralUpTo W (hp.stopField hs) hf T ω := by
    filter_upwards [hj,ha] with ω hw hw' using hw.trans (congrArg (Real.sqrt 2 * ·) (hw' le_rfl))
  rw [integral_congr_ae heq,integral_const_mul,h0,mul_zero]

open Unified.Stable

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem simple_mean {g : Ω × Point → ℝ} (D : MarkedPRM α P F) (h : SimpleWindow α F g)
    (T : ℝ≥0) : Integrable (D.value g T) P ∧ (∫ ω, D.value g T ω ∂P) = 0 := by
  have hm := D.process_martingale h.pred h.square
  refine ⟨(hm.integrable T).congr (D.value_ae h T).symm,?_⟩
  have he := hm.setIntegral_eq (show 0 ≤ T from bot_le) (s:=univ) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,integral_congr_ae (D.process_zero h.pred h.square)] at he
  rw [integral_congr_ae (D.value_ae h T),← he]
  simp

theorem simple_comp {g : Ω × Point → ℝ} (D : MarkedPRM α P F) (h : SimpleWindow α F g) :
    Compensated D g (D.value g) := by
  have hc : LocalCost α P g := by
    intro t
    filter_upwards with ω
    have := h.finite ω
    have hi := measure_lt_top (budget α g ω) {p : Point | p.1 ≤ t}
    rwa [budget,withDensity_apply _ (measurableSet_le measurable_fst measurable_const)] at hi
  have ha : Approx α F g (fun _ => g) :=
    ⟨fun _ => h,fun _ _ => le_rfl,fun _ => tendsto_const_nhds⟩
  refine ((D.approx_iff hc h.pred ha _).mp ?_).compensated h.pred hc
  intro t ε he
  simp [he.not_gt]

end SHEClosed.Actual
