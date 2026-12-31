import Unified.ResolveEnvelopeStop

/-! Time-integrated pointwise moment envelopes on finite horizons. At
subquadratic exponents the stopped Gaussian clock needs only its first
moment, so the argument uses the original noise-power clock for both drivers. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified
open Shift Stable Regular Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D : ℝ≥0} {γ q : ℝ} {L : ℕ}
    {W : WhiteNoise P F} {b : Index} {N : MarkedPRM b P F}

theorem Regular.Envelope.white_value (h : WhiteEvolution W γ ξ X u)
    (D : ℝ≥0) (hq : 1 ≤ q) (hq2 : q < 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ValueBound P τ ξ X u D 2 (2*γ) q (ENNReal.ofReal (Tail.gaussConst q)) := by
  intro T _ ε he x
  have ht := lt_add_of_pos_right (T:ℝ) he.1
  obtain ⟨hp,hl,hw⟩ := h.smoothed T ht x
  have hγ : 0 ≤ γ := le_trans (by norm_num) h.admissible.1
  have hm := white_moment W (hp.stopField hτ) (white_stop_local hl τ) T hq
  have hc := stopped_clock_mean (P:=P) h.paths.predictable hτ hγ
    (by norm_num : (0:ℝ) < 2) (MildKernel.good_onTime ht x).1 T
  have hpow (v : ℝ≥0∞) : v ^ (q/2) ≤ 1 + v := by
    rcases le_total v 1 with hv|hv
    · exact (ENNReal.rpow_le_one hv (by linarith)).trans le_self_add
    · have hs := ENNReal.rpow_le_rpow_of_exponent_le hv (show q/2 ≤ 1 by linarith)
      rw [ENNReal.rpow_one] at hs
      exact hs.trans le_add_self
  simp only [smoothWeight,div_one,← hc]
  refine le_trans ?_ (hm.trans (mul_le_mul_right ?_ _))
  · refine le_trans ?_ (lintegral_mono' (μ := P.restrict {ω | (T : WithTop ℝ≥0) ≤ τ ω})
      Measure.restrict_le_self le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (F.le _ _ (hτ.measurableSet_ge T)),
      ae_restrict_of_ae (white_stop W hp hl T hτ),ae_restrict_of_ae hw] with ω hω hs heq
    rw [add_sub_cancel_left] at heq
    rw [heq,add_sub_cancel_left,hs hω]
  · refine (lintegral_mono (fun ω => hpow _)).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

theorem Shift.WhiteStart.envelope_of_lt (h : WhiteStart W γ ξ X u)
    (hD : 0 < D) (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    (hjq : 2*γ < q) (hq2 : q < 2) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C := by
  have hj : 1 ≤ 2*γ := by linarith [h.1.admissible.1]
  exact Regular.Envelope.bound hD (by norm_num : (1:ℝ) ≤ 2) le_rfl hj hjq hq2
    ENNReal.ofReal_lt_top h.1.paths h.2 hL h.1.global_clock
    (Regular.Envelope.white_value h.1 D (hj.trans hjq.le) hq2)

theorem Shift.JumpStart.envelope_of_lt (h : JumpStart N γ ξ X u)
    (hD : 0 < D) (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L)
    (hjq : b.val*γ < q) (hqa : q < b.val) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C := by
  have hj : 1 ≤ b.val * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans b.property.1)).mp h.1.admissible.1
  refine Regular.Envelope.bound hD b.property.1.le b.property.2.le hj hjq
    (hqa.trans b.property.2) (jumpConstant_finite b q) h.1.paths h.2 hL h.1.global_clock ?_
  intro τ hτ T _ ε he x
  have hx := jump_smoothed_estimate h.1 T (lt_add_of_pos_right (T:ℝ) he.1) x hτ
    (hj.trans hjq.le) hqa one_pos
  simpa only [smoothWeight,div_one,add_sub_cancel_left] using hx

theorem Shift.WhiteStart.envelope (h : WhiteStart W γ ξ X u)
    (hD : 0 < D) (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L) :
    ∃ q : ℝ, 2*γ < q ∧ q < 2 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C := by
  obtain ⟨q,hj,hq⟩ := exists_between (show 2*γ < 2 by linarith [h.1.admissible.2])
  exact ⟨q,hj,hq,h.envelope_of_lt hD hL hj hq⟩

theorem Shift.JumpStart.envelope (h : JumpStart N γ ξ X u)
    (hD : 0 < D) (hL : ∀ᵐ ω ∂P, ((ξ ω).mass : ℝ) ≤ L) :
    ∃ q : ℝ, b.val*γ < q ∧ q < 2 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (D:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C := by
  have hj : b.val*γ < b.val :=
    mul_lt_of_lt_one_right (zero_lt_one.trans b.property.1) h.1.admissible.2
  obtain ⟨q,hq,ha⟩ := exists_between hj
  exact ⟨q,hq,ha.trans b.property.2,h.envelope_of_lt hD hL hq ha⟩

end Unified
#print axioms Unified.Shift.WhiteStart.envelope_of_lt
#print axioms Unified.Shift.JumpStart.envelope_of_lt
#print axioms Unified.Shift.WhiteStart.envelope
#print axioms Unified.Shift.JumpStart.envelope
