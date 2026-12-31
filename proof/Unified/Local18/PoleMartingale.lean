import Unified.Local18.PoleClock
import Unified.RenewBlock
import Unified.MildIdentities

/-! At any fixed positive lag the stochastic heat test is globally
square-integrable. In particular its stopped versions are restrictions
of one true martingale on the original filtered space. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_pole_energy (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    (∫⁻ ω, Tail.clock 2 0 1 (poleField γ u ε x) ω ∂P) < ∞ := by
  let f := Tail.clock 2 0 1 (poleField γ u ε x)
  have hq : (1:ℝ) ≤ (2/γ)/2 := by linarith [(white_exponents h.admissible).1]
  refine lt_of_le_of_lt (lintegral_mono (g := fun ω => 1 + f ω ^ ((2/γ)/2)) ?_) ?_
  · intro ω
    rcases le_total (f ω) 1 with lo | hi
    · exact lo.trans le_self_add
    have a : f ω ≤ f ω ^ ((2/γ)/2) := by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hi hq
    exact a.trans le_add_self
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_lt_top.mpr ⟨by simp,white_pole_clock h he x⟩

theorem white_pole_mem (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    MemLp (zeroExtendField (poleField γ u ε x)) 2 (volume.prod (P.prod volume)) := by
  have hf := MildKernel.good_onTime (T := 1) (r := 1+ε)
    (by simpa only [NNReal.coe_one] using lt_add_of_pos_right 1 he.1) x
  have mh : PredictableField F (poleField γ u ε x) :=
    predictable_integrand h.paths.predictable γ hf.1
  have mm := mh.measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq mm.aestronglyMeasurable]
  refine ⟨(mm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [mh.totalEnergy_eq]
  refine lt_of_eq_of_lt (lintegral_congr ?_) (white_pole_energy h he x)
  intro ω
  rw [Tail.clock, NNReal.coe_zero, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (1:ℝ≥0)
  · rw [indicator_of_mem hs]
    simp only [zeroExtendField, ite_eq_left hs.1.le, eNorm_pow, ENNReal.rpow_two]
  rw [indicator_of_notMem hs]
  have hn : s.toNNReal ∉ Ioc (0:ℝ≥0) 1 := fun ht =>
    hs ⟨Real.toNNReal_pos.mp ht.1,Real.toNNReal_le_iff_le_coe.mp ht.2⟩
  simp [zeroExtendField, poleField, integrand, onTime, hn]

theorem pole_martingale (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) (p : PredictableField F (poleField γ u ε x))
    (l : LocallySquareIntegrable P (poleField γ u ε x)) :
    Martingale (localIntegral W p l) F P := by
  have hf := white_pole_mem h he x
  obtain ⟨Y,hy,eq,cont⟩ := exists_continuous_integral_martingale W p hf
  have e := localIntegral_eq_continuous_version W p l hf cont
    (fun t => (eq t).trans (integralProcess_ae W p hf t).symm)
  exact hy.congr (localIntegral_spec W p l).2.2.1 (fun t => e.mono fun _ hω => (hω t).symm)

omit m in
theorem pole_restrict {ε : ℝ} {t : ℝ≥0} (ht : t ≤ 1) (x : ℝ) (γ : ℝ) (u : Paths.Field Ω) :
    integrand γ u (onTime t (MildKernel.φ (1+ε) x)) =
      stopField (fun _ => (t : WithTop ℝ≥0)) (poleField γ u ε x) := by
  funext s ω y
  simp only [stopField, WithTop.coe_le_coe, poleField, integrand, onTime]
  by_cases h : s ∈ Ioc (0:ℝ≥0) t
  · rw [ite_eq_left (show 0 < s ∧ s ≤ t from h),indicator_of_mem h,
      indicator_of_mem (show s ∈ Ioc (0:ℝ≥0) 1 from ⟨h.1,h.2.trans ht⟩)]
  rw [ite_eq_right (show ¬ (0 < s ∧ s ≤ t) from h),indicator_of_notMem h,zero_mul]

theorem white_backward_pole (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      ∀ t : ℝ≥0, t ≤ 1 → ∀ᵐ ω ∂P, evolve (X t ω) (1+ε-t) x = M t ω := by
  have ht : ((1:ℝ≥0) : ℝ) < 1+ε := by simpa using he.1
  obtain ⟨p,l,_⟩ := h.smoothed 1 ht x
  have hm := pole_martingale h he x p l
  refine ⟨_,(martingale_const F P (evolve μ (1+ε) x)).add (hm.smul (Real.sqrt 2)),?_⟩
  intro t h1
  obtain ⟨q,k,eq⟩ := h.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) x
  have stop := stopped_local W p l (τ := fun _ => t) (isStoppingTime_const _ _) q k
    (pole_restrict h1 x γ u)
  filter_upwards [eq,stop] with ω hω hs
  rw [hω,hs t,min_self]
  rfl

end Unified.Local18
