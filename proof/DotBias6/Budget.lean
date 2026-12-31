import DotBias6.Sampling
import Unified.TailJumpLocal
import Mathlib.Probability.Process.LocalProperty

/-! Entropy to clock, directly from a local martingale. No completion
of the biased law or integrability of its clock is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Q : Measure Ω} [IsProbabilityMeasure Q] {L A Z : ℝ≥0 → Ω → ℝ}
  {θ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {c E : ℝ}

theorem stopped_path {ω : Ω} (h : IsCadlag (fun t => L t ω))
    (ρ : Ω → WithTop ℝ≥0) :
    IsCadlag (fun s => stoppedProcess L ρ s ω) := by
  simp only [stoppedProcess]
  cases ρ ω with
  | top =>
    have e : (fun s : ℝ≥0 => L (min (s : WithTop ℝ≥0) ⊤).untopA ω) =
        fun s => L s ω := by
      funext s
      rw [min_eq_left le_top]
      rfl
    rw [e]
    exact h
  | coe r =>
    have he : (fun s : ℝ≥0 => L (min (s : WithTop ℝ≥0) ↑r).untopA ω) =
        fun s => L (min r s) ω := by
      funext s
      rw [← WithTop.coe_min, min_comm s r]
      rfl
    rw [he]
    exact Unified.Tail.cadlag_min h r

/-- Sampling at a bounded time after a single localizing cut. A zero
localizing time kills the sample and the original initial value is zero. -/
theorem local_cut_mean (hL : Locally (fun X => Martingale X F Q) F L Q)
    (hcad : ∀ᵐ ω ∂Q, IsCadlag (fun t => L t ω)) (h0 : ∀ᵐ ω ∂Q, L 0 ω = 0)
    (hθ : IsStoppingTime F θ) (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) (n : ℕ) :
    let ζ := fun ω => min (θ ω) (hL.localSeq n ω)
    Integrable (stoppedValue L ζ) Q ∧ (∫ ω, stoppedValue L ζ ω ∂Q) = 0 := by
  intro ζ
  let ρ := hL.localSeq n
  let Y := stoppedProcess (fun s => {ω | ⊥ < ρ ω}.indicator (L s)) ρ
  have hm : Martingale Y F Q := hL.stoppedProcess_localSeq n
  have eq : ∀ᵐ ω ∂Q, ∀ t, Y t ω = stoppedProcess L ρ t ω := by
    filter_upwards [h0] with ω hw t
    unfold Y
    rw [stoppedProcess_indicator_comm]
    by_cases h : ⊥ < ρ ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      unfold stoppedProcess
      rw [le_bot_iff.mp (le_of_not_gt h),min_eq_right bot_le]
      exact hw.symm
  have hc : ∀ᵐ ω ∂Q, IsCadlag (fun s => Y s ω) := by
    filter_upwards [eq,hcad] with ω he hw
    rw [show (fun s => Y s ω) = (fun s => stoppedProcess L ρ s ω) from funext he]
    exact stopped_path hw ρ
  have he : stoppedValue Y θ =ᵐ[Q] stoppedValue L ζ := by
    filter_upwards [eq] with ω h
    change Y (θ ω).untopA ω = _
    rw [h]
    exact stoppedValue_stoppedProcess_apply ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne
  have hz : Y 0 =ᵐ[Q] (fun _ => 0) := by
    filter_upwards [eq,h0] with ω h hw
    rw [h,stoppedProcess_eq_of_le (show ((0:ℝ≥0):WithTop ℝ≥0) ≤ ρ ω from bot_le),hw]
  obtain ⟨hi,hi'⟩ := mean_at_stop hm hc hθ hT
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans
    (hi'.trans ((integral_congr_ae hz).trans (by simp)))⟩

/-- E[log D] is a finite expectation. Providing a bound only for Lean's
totalized integral would allow an infinite expectation to read as zero. -/
def EntropyThrough (Q : Measure Ω) (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ)
    (θ : Ω → WithTop ℝ≥0) (E : ℝ) : Prop :=
  ∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
    Integrable (fun ω => Real.log (stoppedValue Z ζ ω)) Q ∧
    (∫ ω, Real.log (stoppedValue Z ζ ω) ∂Q) ≤ E

theorem entropy_clock_budget
    (hL : Locally (fun X => Martingale X F Q) F L Q)
    (hcad : ∀ᵐ ω ∂Q, IsCadlag (fun t => L t ω)) (h0 : ∀ᵐ ω ∂Q, L 0 ω = 0)
    (hc : 0 < c) (hA : ∀ᵐ ω ∂Q, ∀ t ≤ T, 0 ≤ A t ω)
    (hid : ∀ᵐ ω ∂Q, ∀ t ≤ T, Real.log (Z t ω) = L t ω + c * A t ω)
    (hθ : IsStoppingTime F θ) (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (hE : EntropyThrough Q F Z θ E) :
    Integrable (stoppedValue A θ) Q ∧ (∫ ω, stoppedValue A θ ω ∂Q) ≤ E / c := by
  let ρ := hL.localSeq
  let ζ := fun n ω => min (θ ω) (ρ n ω)
  have hz (n) : IsStoppingTime F (ζ n) :=
    hθ.min (hL.isLocalizingSequence_localSeq.isStoppingTime n)
  have ht (n ω) : (ζ n ω).untopA ≤ T := by
    have : (ζ n ω).untopA ≤ (T : WithTop ℝ≥0).untopA :=
      WithTop.untopA_mono (WithTop.coe_lt_top T).ne ((min_le_left ..).trans (hT ω))
    exact this
  let X := fun n => stoppedValue A (ζ n)
  have hn (n) : ∀ᵐ ω ∂Q, 0 ≤ X n ω := hA.mono fun ω h => h _ (ht n ω)
  have hcut (n) : Integrable (X n) Q ∧ (∫ ω, X n ω ∂Q) ≤ E / c := by
    obtain ⟨hu,hu'⟩ := hE (ζ n) (hz n) (fun _ => min_le_left ..)
    have hv : Integrable (stoppedValue L (ζ n)) Q ∧
        (∫ ω, stoppedValue L (ζ n) ω ∂Q) = 0 := local_cut_mean hL hcad h0 hθ hT n
    have he : (fun ω => Real.log (stoppedValue Z (ζ n) ω) - stoppedValue L (ζ n) ω)
        =ᵐ[Q] (fun ω => c * X n ω) := by
      filter_upwards [hid] with ω hw
      exact sub_eq_iff_eq_add.mpr ((hw _ (ht n ω)).trans (add_comm ..))
    have hi := (hu.sub hv.1).congr he
    have hix : Integrable (X n) Q := by
      simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hi.const_mul c⁻¹
    refine ⟨hix,(le_div_iff₀ hc).mpr ?_⟩
    rw [mul_comm,← integral_const_mul,← integral_congr_ae he,
      integral_sub hu hv.1,hv.2,sub_zero]
    exact hu'
  have hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (stoppedValue A θ ω)) := by
    filter_upwards [hL.isLocalizingSequence_localSeq.tendsto_top] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n h
    have e : ζ n ω = θ ω := min_eq_left ((hT ω).trans h.le)
    simp only [X,stoppedValue,e]
  have hnn : ∀ᵐ ω ∂Q, 0 ≤ stoppedValue A θ ω := by
    filter_upwards [hlim,ae_all_iff.mpr hn] with ω hw hp
    exact ge_of_tendsto hw (Eventually.of_forall hp)
  have hh : (∫⁻ ω, ENNReal.ofReal (stoppedValue A θ ω) ∂Q) ≤ ENNReal.ofReal (E/c) := by
    have hm (n) := (hcut n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (μ := Q)
      (u := atTop) hm).trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_))))
    · filter_upwards [hlim] with ω h
      exact (ENNReal.tendsto_ofReal h).liminf_eq.symm.le
    · rw [← ofReal_integral_eq_lintegral_ofReal (hcut n).1 (hn n)]
      exact ENNReal.ofReal_le_ofReal (hcut n).2
  have hi : Integrable (stoppedValue A θ) Q := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n =>
      (hcut n).1.aestronglyMeasurable) hlim, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hh.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hnn] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw]
  have he : 0 ≤ E / c := (integral_nonneg_of_ae (hn 0)).trans (hcut 0).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hh
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff he).mp hh⟩

#check @entropy_clock_budget
#print axioms local_cut_mean
#print axioms entropy_clock_budget
end DotBias6
