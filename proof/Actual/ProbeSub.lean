import Actual.SpatialField
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
open Limit
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {G : ℝ≥0 → Ω → ℝ → ℝ}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem probe_square (hp : PredictableField F G)
    (he : (∫⁻ ω, Tail.clock 2 0 T G ω ∂P) ≠ ∞) :
    Square P (stopField (fun _ => T) G) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => T
  have hs : IsStoppingTime F τ := isStoppingTime_const _ _
  have hm := (hp.stopField hs).measurable_zeroExtend
  have hf : MemLp (zeroExtendField (stopField τ G)) 2 (volume.prod (P.prod volume)) := by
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
  exact hf

theorem subtract (W : WhiteNoise P F) {J : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F G) (hi : LocallySquareIntegrable P G)
    (he : (∫⁻ ω, Tail.clock 2 0 T G ω ∂P) ≠ ∞)
    (hq : PredictableField F J) (hj : LocallySquareIntegrable P J)
    (hf : (∫⁻ ω, Tail.clock 2 0 T J ω ∂P) ≠ ∞)
    (hd : PredictableField F (G-J)) (hk : LocallySquareIntegrable P (G-J)) :
    ∀ᵐ ω ∂P, localIntegral W hp hi T ω - localIntegral W hq hj T ω =
      localIntegral W hd hk T ω := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => T
  have ht : IsStoppingTime F τ := isStoppingTime_const _ _
  have h1 := probe_square hp he
  have h2 := probe_square hq hf
  have heq : stopField τ G = stopField τ (G-J) + stopField τ J := by
    funext t ω x
    simp only [stopField,Pi.sub_apply,Pi.add_apply]
    split_ifs <;> simp
  have h3 : Square P (stopField τ (G-J)) := by
    rw [eq_sub_iff_add_eq.mpr heq.symm,Square,Gaussian.TailWalsh.extend_sub]
    exact MemLp.sub h1 h2
  have ha : integralUpTo W (hp.stopField ht) h1 T =
      integralUpTo W (hd.stopField ht) h3 T +
        integralUpTo W (hq.stopField ht) h2 T := by
    have hsum : PredictableField F (stopField τ (G-J) + stopField τ J) := heq ▸ hp.stopField ht
    rw [← integral_add W (hd.stopField ht) (hq.stopField ht) h3 h2 hsum (heq ▸ h1) T]
    congr 1
  filter_upwards [Gaussian.localIntegral_agrees_stop W hp hi ht h1 T,
    Gaussian.localIntegral_agrees_stop W hq hj ht h2 T,
    Gaussian.localIntegral_agrees_stop W hd hk ht h3 T,
    Lp.coeFn_add (integralUpTo W (hd.stopField ht) h3 T) (integralUpTo W (hq.stopField ht) h2 T)]
    with ω u₁ u₂ u₃ u₄
  rw [u₁ le_rfl,u₂ le_rfl,u₃ le_rfl,ha,u₄,Pi.add_apply,add_sub_cancel_right]

omit m in
theorem delta_window (u : Paths.Field Ω) (γ : ℝ) (T : ℝ≥0) (x z : ℝ) :
    (fun s ω y => inner ℝ (1:ℝ) (Tail.window 0 T (delta u γ T x z) s ω y)) =
      delta u γ T x z := by
  funext s ω y
  by_cases h : s ∈ Ioc 0 T <;> simp [Tail.window,delta,probe,Gaussian.integrand,onTime,h]

omit m in
theorem delta_mark (u : Paths.Field Ω) (γ : ℝ) (T : ℝ≥0) (x z : ℝ) :
    Stable.markedSlice (fun ω s y => inner ℝ (1:ℝ) (delta u γ T x z s ω y)) 0 T univ =
      Stable.timeMarkField γ u (terminal T x) - Stable.timeMarkField γ u (terminal T z) := by
  funext p
  by_cases h : p.2.1 ∈ Ioc 0 T <;>
    simp [Stable.markedSlice,Stable.timeMarkField,delta,probe,Gaussian.integrand,terminal,onTime,h,sub_mul]

end SHEClosed.Actual.Regularity
