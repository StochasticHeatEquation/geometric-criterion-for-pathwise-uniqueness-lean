import DotBias6.StopLaw

/-! Stopped truncated entropy, using log(x/y) ≤ x/y − 1
under the same terminal bias. Neither a moment of the running maximum
nor a finite untruncated entropy is required. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {σ τ : Ω → WithTop ℝ≥0}

def negLog (x : ℝ) := max (-log x) 0

theorem negLog_mul {x : ℝ} (hx : 0 ≤ x) : x * negLog x ≤ 1 / exp 1 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul]
    positivity
  have he := Real.log_le_sub_one_of_pos (div_pos (exp_pos (-1)) h)
  rw [Real.log_div (exp_pos _).ne' h.ne',Real.log_exp] at he
  have ht : - log x ≤ exp (-1) / x := by linarith
  rw [negLog,mul_max_of_nonneg _ _ h.le,mul_zero]
  refine max_le ?_ (by positivity)
  rw [mul_comm,one_div,← Real.exp_neg]
  exact (le_div_iff₀ h).mp ht

theorem pos_at_stop (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂law P Z T, 0 < stoppedValue Z τ ω := by
  filter_upwards [positive hm hn hc h0 T] with ω h
  obtain ⟨r,hr,h⟩ := h
  have hle := WithTop.untopA_mono (WithTop.coe_lt_top T).ne (ht ω)
  exact hr.trans_le (h (τ ω).untopA hle).1

variable [F.IsComplete P]

theorem stopped_negative (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (hs : IsStoppingTime F τ)
    (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    let V := fun ω => negLog (stoppedValue Z τ ω)
    Integrable V (law P Z T) ∧ (∫ ω, V ω ∂law P Z T) ≤ 1 / exp 1 := by
  intro V
  have hm' := stop_meas hm hc hs ht
  have hv : Measurable[hs.measurableSpace] V := hm'.log.neg.max measurable_const
  have h := stop_transfer hm hn hc hs ht hv
  let U := fun ω => stoppedValue Z τ ω * V ω
  have hU : Measurable U := (hm'.mul hv).mono hs.measurableSpace_le le_rfl
  have hu : ∀ᵐ ω ∂P, 0 ≤ U ω ∧ U ω ≤ 1 / exp 1 := by
    filter_upwards [hn] with ω hw
    exact ⟨mul_nonneg (hw _) (le_max_right ..),negLog_mul (hw _)⟩
  have hi : Integrable U P := (integrable_const (1 / exp 1)).mono' hU.aestronglyMeasurable
    (hu.mono fun ω hω => by rw [Real.norm_eq_abs,abs_of_nonneg hω.1]; exact hω.2)
  refine ⟨h.1.mpr hi, h.2.trans_le ((integral_mono_ae hi (integrable_const (1 / exp 1))
    (hu.mono fun _ hω => hω.2)).trans ?_)⟩
  simp

theorem trunc_int (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hs : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω => min l (log (stoppedValue Z τ ω))) (law P Z T) := by
  letI : IsProbabilityMeasure (law P Z T) := probability hm hn h0 T
  have h := (stopped_negative hm hn hc hs ht).1
  have hm' := (stop_meas hm hc hs ht).mono hs.measurableSpace_le le_rfl
  refine ((integrable_const l).add h).mono'
    (measurable_const.min hm'.log).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |min l (log (stoppedValue Z τ ω))| ≤ l + max (-log (stoppedValue Z τ ω)) 0
  exact abs_le.mpr ⟨le_min (by linarith [le_max_right (-log (stoppedValue Z τ ω)) (0:ℝ)])
    (by linarith [le_max_left (-log (stoppedValue Z τ ω)) (0:ℝ)]),
    (min_le_left ..).trans (le_add_of_nonneg_right (le_max_right ..))⟩

theorem capped_log_le {x y l K : ℝ} (hx : 0 < x) (hy : 0 < y) (hlK : l + 1 ≤ K) :
    min l (log x) ≤ min K (log y) + x / y - 1 := by
  rcases le_total K (log y) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left l (log x),div_pos hx hy]
  · rw [min_eq_right h]
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at hh
    linarith [min_le_right l (log x)]

set_option maxHeartbeats 550000 in
theorem trunc_at_stop (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hs : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    {l K : ℝ} (hl : 0 ≤ l) (hlK : l + 1 ≤ K) :
    let Q := law P Z T
    (∫ ω, min l (log (stoppedValue Z τ ω)) ∂Q) ≤ ∫ ω, min K (log (Z T ω)) ∂Q := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  let ρ : Ω → WithTop ℝ≥0 := fun _ => ↑T
  have hτ : IsStoppingTime F ρ := isStoppingTime_const F T
  have he : stoppedValue Z ρ = Z T := rfl
  have hT (_ω : Ω) : (T : WithTop ℝ≥0) ≤ ↑T := le_rfl
  have hy : Integrable (fun ω => min K (log (Z T ω))) Q :=
    by
      have h := trunc_int hm hn hc h0 hτ (T := T) hT (by linarith : 0 ≤ K)
      rw [he] at h
      exact h
  have hx := trunc_int hm hn hc h0 hs ht hl
  let R := fun ω => stoppedValue Z τ ω / Z T ω
  have hr : Integrable R Q ∧ (∫ ω, R ω ∂Q) ≤ 1 := by
    have h := ratio_bound hm hn hc h0 hs hτ (show τ ≤ ρ from ht) (T := T) hT
    dsimp only at h
    rw [he] at h
    exact h
  have hpos : ∀ᵐ ω ∂Q, 0 < Z T ω :=
    by
      have h := pos_at_stop hm hn hc h0 (τ := ρ) (T := T) hT
      rw [he] at h
      exact h
  refine (integral_mono_ae hx ((hy.add hr.1).sub (integrable_const (1 : ℝ))) ?_).trans ?_
  · filter_upwards [pos_at_stop hm hn hc h0 ht,hpos] with ω h h'
    exact capped_log_le h h' hlK
  · change (∫ ω, (min K (log (Z T ω)) + R ω) - 1 ∂Q) ≤ _
    rw [integral_sub (show Integrable (fun ω => min K (log (Z T ω)) + R ω) Q from hy.add hr.1) (integrable_const (1 : ℝ)), integral_add hy hr.1,
      integral_const,probReal_univ,one_smul]
    linarith [hr.2]

#print axioms stopped_negative
#print axioms trunc_at_stop
end DotBias6
