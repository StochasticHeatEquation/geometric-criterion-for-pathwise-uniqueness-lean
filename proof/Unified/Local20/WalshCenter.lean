import Unified.Local20.SameNoise
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional centering of the original weighted Walsh convolution.
The integrable maximal norm removes the scalar energy stops on each
event in the initial sigma-field. -/
open MeasureTheory Set Filter ProbabilityTheory SheTheorem
open scoped NNReal ENNReal InnerProductSpace Topology
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → Hilbert} {H : Ω → Field} {G : Set Ω}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {p : Tail.Pred F (driver H)}
    {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}

theorem walsh_center (j : Tail.Walsh W e p hf M)
    (hc : (∫⁻ ω, Tail.clock 2 0 1 (driver H) ω ^ ((1:ℝ)/2) ∂P) < ∞)
    (hG : MeasurableSet[F 0] G) (x : Hilbert) :
    (∫ ω in G, ⟪x,M 1 ω⟫_ℝ ∂P) = 0 := by
  have hm := j.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  rw [lintegral_congr_ae (Tail.maximum_eq j.zero 1)] at hm
  have ht := hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)
  have hp : AEMeasurable (Tail.peak (Tail.size M) 1) P := (Tail.peak_meas_cadlag j.1 (fun ω => (j.2.1 ω).isCadlag) 1).aemeasurable
  have hfin := ae_lt_top' hp ht.ne
  have hbound := (integrable_toReal_of_lintegral_ne_top hp ht.ne).const_mul ‖x‖
  obtain ⟨q,l,he⟩ := j.scalarize x
  let K := fun t ω z => ⟪x,Tail.window 0 1 (driver H) t ω z⟫_ℝ
  let Z := localIntegral W q l
  let Y := fun n => stoppedProcess Z (energyStop K n)
  have hj := localIntegral_spec W q l
  have hY (n : ℕ) : Martingale (Y n) F P := hj.2.2.2.2 n
  have hz (n : ℕ) : (∫ ω in G, Real.sqrt 2 * Y n 1 ω ∂P) = 0 := by
    have hz' : Y n 0 = 0 := by
      funext ω
      unfold Y
      rw [stoppedProcess_eq_of_le
        (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ energyStop K n ω from bot_le)]
      exact congrFun hj.2.1 ω
    rw [integral_const_mul,← (hY n).setIntegral_eq (show (0:ℝ≥0) ≤ 1 by norm_num) hG,hz']
    simp
  have hlim : Tendsto (fun n => ∫ ω in G, Real.sqrt 2 * Y n 1 ω ∂P) atTop
      (𝓝 (∫ ω in G, ⟪x,M 1 ω⟫_ℝ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (((hY n).integrable 1).const_mul _).integrableOn.aestronglyMeasurable)
      hbound.integrableOn ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae hfin] with ω hw hh
      let s := min ((1:ℝ≥0) : WithTop ℝ≥0) (energyStop K n ω)
      have hs : s ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top 1)).ne
      have hs' : s.untopA ≤ 1 := (WithTop.untopA_le_iff hs).mpr (min_le_left ..)
      change ‖Real.sqrt 2 * Z s.untopA ω‖ ≤ ‖x‖ * (Tail.peak (Tail.size M) 1 ω).toReal
      rw [show Real.sqrt 2 * Z s.untopA ω = ⟪x,M s.untopA ω⟫_ℝ from (hw _).symm]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hh.ne (le_iSup₂_of_le _ hs' le_rfl)
    · filter_upwards [ae_restrict_of_ae he,
        ae_restrict_of_ae (l.isLocalizingSequence q).tendsto_top] with ω hw hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top 1))] with n hn
      unfold Y
      rw [stoppedProcess_eq_of_le hn.le]
      exact hw 1
  simp_rw [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Unified.Local20

#check Unified.Local20.walsh_center
#print axioms Unified.Local20.walsh_center
