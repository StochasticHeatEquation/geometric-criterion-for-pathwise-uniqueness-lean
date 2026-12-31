import Unified.Theory09.Actual
import Unified.MildGaussianBase

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H K : ℝ≥0 → Ω → ℝ → ℝ}

theorem walsh_mean (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (t : ℝ≥0) :
    (∫ ω, integralUpTo W h hf t ω ∂P) = 0 := by
  have he := (integralProcess_martingale W h hf).setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le)
    MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,← integral_congr_ae (integralProcess_ae W h hf 0),
    ← integral_congr_ae (integralProcess_ae W h hf t), integralUpTo_zero,
    integral_congr_ae (Lp.coeFn_zero ℝ 2 P)] at he
  simpa using he.symm

theorem walsh_cross (W : WhiteNoise P F) (h : PredictableField F H) (g : PredictableField F K)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (hg : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume))) (t : ℝ≥0) :
    (∫ ω, integralUpTo W h hf t ω * integralUpTo W g hg t ω ∂P) =
      ∫ p, zeroExtendField (timeWindow 0 t H) p * zeroExtendField (timeWindow 0 t K) p
        ∂volume.prod (P.prod volume) := by
  have he : ⟪integralUpTo W h hf t, integralUpTo W g hg t⟫ =
      ⟪(timeWindow_memLp hf 0 t).toLp _,(timeWindow_memLp hg 0 t).toLp _⟫ :=
    (closureIntegral W).inner_map_map _ _
  rw [L2.inner_def,L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards with ω
    simp [mul_comm]
  · filter_upwards [(timeWindow_memLp hf 0 t).coeFn_toLp,
      (timeWindow_memLp hg 0 t).coeFn_toLp] with p hp hq
    simp [hp,hq,mul_comm]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem stopped_walsh (W : WhiteNoise P F) (h : PredictableField F H)
    (hl : LocallySquareIntegrable P H) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (hf : MemLp (zeroExtendField (stopField σ H)) 2 (volume.prod (P.prod volume)))
    (t : ℝ≥0) :
    stoppedProcess (localIntegral W h hl) σ t =ᵐ[P]
      (integralUpTo W (h.stopField hσ) hf t : Ω → ℝ) := by
  have he := (localIntegral_spec W h hl).1
  have hn (n : ℕ) := h.isStoppingTime_energyStop n
  have hm (n : ℕ) := h.memLp_energyStop (P := P) n
  filter_upwards [(hl.isLocalizingSequence h).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.integralUpTo_agrees_stop W (h.stopField hσ) hf (hn n) t,
    ae_all_iff.mpr fun n => integralUpTo_stopped_ae W (h.stopField (hn n)) (hm n) hσ
      (he.2 n) (continuous_stopped_path _ he.1) t] with ω hw ha hb
  obtain ⟨n,hn'⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have eq : integralUpTo W ((h.stopField hσ).stopField (hn n)) (stopField_memLp (hn n) hf) t =
      integralUpTo W ((h.stopField (hn n)).stopField hσ) (stopField_memLp hσ (hm n)) t := by
    congr 1
    funext r w y
    unfold stopField
    split_ifs <;> rfl
  rw [ha n hn'.le,eq,hb n]
  have ht : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  have hs : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤ t :=
    (WithTop.untopA_le_iff ht).mpr (min_le_left ..)
  exact (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hn'.le)).symm

end Unified.Theory09
