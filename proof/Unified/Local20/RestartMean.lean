import Unified.Local20.Restart

/-! First moments after a stop. The pathwise clock from the weak
equation does not by itself imply a finite expectation. Use a finite
mean of its root (not the mean of the whole clock). -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {γ a : ℝ} {τ : Ω → ℝ≥0} {μ : FiniteMeasure ℝ}
    {M : ℝ≥0 → Ω → Hilbert}

def MeanPower (P : Measure Ω) (a γ : ℝ) (u : Paths.Field Ω) :=
  (∫⁻ ω, (∫⁻ q, Clock.power u (a*γ) ω q ∂Clock.spaceTime 1) ^ (1/a) ∂P) < ∞

theorem lifted_meas (p : Paths.PredictableField F.predictable u) (ω : Ω) :
    Measurable (lifted u ω) := by
  have h := (lifted_pred p).meas.comp
    ((measurable_const (a := ω)).prodMk (measurable_id (α := ℝ × ℝ)))
  simpa only [Function.comp_def,readField,lifted,id_eq,Real.toNNReal_coe] using! h

theorem power_mean (p : Paths.PredictableField F.predictable u) (hγ : 0 ≤ γ)
    (ha : 0 < a) (hi : MeanPower P a γ u) :
    (∫⁻ ω, Tail.clock a 0 1 (driver (amplitude γ u)) ω ^ (1/a) ∂P) < ∞ := by
  unfold MeanPower at hi
  obtain ⟨C,hC,hc⟩ := raw_clock_bound (Ω := Ω) ha
  have hn : ‖restrictHeat‖ ≤ 1 := by
    unfold restrictHeat
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC hi)
  rw [← lintegral_const_mul' _ _ hC.ne]
  apply lintegral_mono
  intro ω
  have hm : Measurable (amplitude γ u ω) := (lifted_meas p ω).pow_const γ
  have he : eLpNorm' (amplitude γ u ω) a slab =
      (∫⁻ q, Clock.power u (a*γ) ω q ∂Clock.spaceTime 1) ^ (1/a) := by
    rw [eLpNorm',slab_eq,Clock.spaceTime,NNReal.coe_one]
    apply congrArg (fun r : ℝ≥0∞ => r ^ (1/a))
    apply lintegral_congr
    intro q
    simp only [amplitude,lifted,Clock.power,← ofReal_norm,Real.norm_of_nonneg
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _),← ENNReal.ofReal_rpow_of_nonneg
      (NNReal.coe_nonneg _) hγ,ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_mul,mul_comm γ a]
  dsimp only
  rw [← he]
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity)) (hc _ ω hm)
  apply Tail.clock_mono ha.le
  intro s w y
  rw [← restrict_driver]
  exact (restrictHeat.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

private theorem mean_of_maximum [IsProbabilityMeasure P] (p : Paths.PredictableField F.predictable u)
    (hi : Integrable (fun ω => Conv.init 1 (ξ ω)) P)
    (hu : Mild P (start ξ) M (lifted u))
    (hm : Adapted F M) (hz : ∀ᵐ ω ∂P, ∀ s ≤ (0:ℝ≥0), M s ω = 0)
    (hmax : (∫⁻ ω, Tail.maximum 0 1 M ω ∂P) < ∞) :
    FiniteWeighted P 2 (lifted u) := by
  have hM : Integrable (M 1) P := by
    refine ⟨((hm 1).mono (F.le _) le_rfl).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hmax
    filter_upwards [Tail.maximum_eq hz 1] with ω hw
    rw [hw]
    exact le_iSup₂_of_le 1 le_rfl le_rfl
  have hS : Integrable (start ξ) P := restrictHeat.integrable_comp hi
  refine ⟨ae_of_all _ (lifted_meas p),?_,(hS.add hM).norm.congr ?_⟩
  · filter_upwards [hu] with ω hw
    rw [← weighted_two_norm hw]
    exact eNorm_ne_top
  · filter_upwards [hu] with ω hw
    simpa only [Pi.add_apply,toReal_eNorm,normAt,wNorm] using! congrArg ENNReal.toReal (weighted_two_norm hw)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

include e hτ in
theorem white_restart_mean (h : Gaussian.Solution W γ μ X u) (hγ : 0 ≤ γ)
    (hi : Integrable (fun ω => ((X (τ ω) ω).mass : ℝ)) P)
    (hc : MeanPower P 2 γ (Shift.density τ u)) :
    FiniteWeighted P 2 (lifted (Shift.density τ u)) := by
  obtain ⟨M,_,j,hu⟩ := white_restart e hτ h
  have p := Shift.field hτ h.paths.predictable
  have hs := (stopped_init hτ h.paths.adapted h.paths.cadlag hi).2
  refine mean_of_maximum p hs hu j.1 j.zero ?_
  have hm := j.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (power_mean p hγ (by norm_num) hc))

include e hτ in
theorem jump_restart_mean (h : Stable.LocalSolution D γ μ X u) (hγ : 0 ≤ γ)
    (hi : Integrable (fun ω => ((X (τ ω) ω).mass : ℝ)) P)
    (hc : MeanPower P α.val γ (Shift.density τ u)) :
    FiniteWeighted P 2 (lifted (Shift.density τ u)) := by
  obtain ⟨M,j,hu,_⟩ := jump_restart e hτ h
  have p := Shift.field hτ h.paths.predictable
  have hs := (stopped_init hτ h.paths.adapted h.paths.cadlag hi).2
  refine mean_of_maximum p hs hu j.1 j.zero ?_
  have hm := j.moment (driver_pred (amplitude_pred p γ)) MeasurableSet.univ
    (G := univ) MeasurableSet.univ (q := 1) le_rfl α.property.1
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (power_mean p hγ (zero_lt_one.trans α.property.1) hc))

end Unified.Local20

#check Unified.Local20.white_restart_mean
#check Unified.Local20.jump_restart_mean
#print axioms Unified.Local20.white_restart_mean
#print axioms Unified.Local20.jump_restart_mean
