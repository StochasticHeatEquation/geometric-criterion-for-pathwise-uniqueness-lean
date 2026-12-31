import Unified.RegularJumpStop

/-! Localized moments for scalar stable noise with bounded deterministic tests. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Stable Mild

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} {u : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {γ : ℝ} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}

def jumpConstant (a : Index) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Tail.stableConst (maximalConstant a).toReal a.val q)

theorem jumpConstant_finite (a : Index) (q : ℝ) : jumpConstant a q < ∞ :=
  ENNReal.ofReal_lt_top

theorem jump_moment {H : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0}
    (hp : Tail.Pred F H)
    (hi : Compensated D (markedSlice (fun ω s y => H s ω y) 0 T univ) I)
    {q : ℝ} (hq : 1 ≤ q) (hqa : q < a.val) :
    (∫⁻ ω, ENNReal.ofReal |I T ω| ^ q ∂P) ≤
      jumpConstant a q * (1 + ∫⁻ ω, Tail.clock a.val 0 T H ω ∂P) := by
  obtain ⟨J,hj,had,_⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
  have he : (fun ω => ENNReal.ofReal |I T ω| ^ q) =ᵐ[P]
      (fun ω => ENNReal.ofReal |J T ω| ^ q) := by
    filter_upwards [hi.unique hj] with ω hw
    rw [hw T]
  rw [lintegral_congr_ae he]
  have hm : Measurable (fun ω => ENNReal.ofReal |J T ω|) :=
    (continuous_abs.measurable.comp (had.measurable (i := T))).ennreal_ofReal
  refine (Tail.stable_tail (C := (maximalConstant a).toReal)
    hq hqa hm (hp.clock a.val 0 T) ?_).trans (mul_le_mul_right ?_ _)
  · intro l hl
    have hx := hj.tail_stable (H := fun ω s y => H s ω y) hp MeasurableSet.univ (G := univ) MeasurableSet.univ hl
    simp only [univ_inter,Measure.restrict_univ,amplitudeClock_eq] at hx
    rw [ENNReal.ofReal_toReal (maximalConstant_finite a).ne]
    refine (measure_mono ?_).trans hx
    exact fun ω hw => ⟨T,le_rfl,lt_of_not_ge fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hw⟩
  · have he' (x : ℝ≥0∞) : x ^ (q/a.val) ≤ 1 + x := by
      rcases le_total x 1 with hh|hh
      · exact (ENNReal.rpow_le_one hh (div_nonneg (zero_le_one.trans hq)
          (zero_lt_one.trans a.property.1).le)).trans le_self_add
      · have hs := ENNReal.rpow_le_rpow_of_exponent_le hh
          ((div_le_one (zero_lt_one.trans a.property.1)).mpr hqa.le)
        rw [ENNReal.rpow_one] at hs
        exact hs.trans le_add_self
    refine (lintegral_mono (fun ω => he' (Tail.clock a.val 0 T H ω))).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

theorem jump_estimate (h : Shift.JumpEvolution D γ ξ X u)
    {g : Test} (hg : Good g) {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D (timeMarkField γ u g) I)
    (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : 1 ≤ q) (hqa : q < a.val) (_hc : 0 < c) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal |I T ω / c| ^ q ∂P) ≤
      jumpConstant a q * (1 + ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2) / c| ^ a.val *
        moment P τ u (a.val*γ) p ∂Clock.spaceTime T) := by
  have hu := h.paths.predictable
  have hm : Measurable (fun p => g p / c) := hg.1.div_const c
  obtain ⟨J,hj,he⟩ := jump_stop hu hm (jump_div hi c) T hτ
  have hp : Tail.Pred F (SheTheorem.stopField τ
      (Gaussian.integrand γ u (fun p => g p / c))) :=
    (Gaussian.predictable_integrand hu γ hm).stopField hτ
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1
  have hb := jump_moment hp hj hq hqa
  rw [stopped_clock_mean hu hτ hγ (zero_lt_one.trans a.property.1) hm T] at hb
  refine le_trans ?_ hb
  refine le_trans (le_of_eq (setLIntegral_congr_fun (F.le _ _ (hτ.measurableSet_ge T)) ?_))
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  intro ω hw
  simp only [he ω hw]

open HeatStart MildKernel in
theorem jump_smoothed_sub (h : Shift.JumpEvolution D γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x y : ℝ) :
    ∃ I, Compensated D (timeMarkField γ u
        (onTime T (MildKernel.φ r x) - onTime T (MildKernel.φ r y))) I ∧
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) x - evolve (X T ω) (r - T) y =
        evolve (ξ ω) r x - evolve (ξ ω) r y + I T ω := by
  obtain ⟨I,hi,he⟩ := h.smoothed T hr x
  obtain ⟨J,hj,hf⟩ := h.smoothed T hr y
  refine ⟨I-J,?_,?_⟩
  · convert hi.sub hj using 1
    ext z
    simp only [timeMarkField,Pi.sub_apply,sub_mul]
  · filter_upwards [he,hf] with ω hx hy
    rw [hx,hy]
    exact add_sub_add_comm ..

open HeatStart MildKernel

theorem jump_smoothed_estimate (h : Shift.JumpEvolution D γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x : ℝ) (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : 1 ≤ q) (hqa : q < a.val) (hc : 0 < c) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |(evolve (X T ω) (r - T) x - evolve (ξ ω) r x) / c| ^ q ∂P) ≤
      jumpConstant a q * (1 + ∫⁻ p,
        ENNReal.ofReal |onTime T (MildKernel.φ r x) (p.1.toNNReal,p.2) / c| ^ a.val *
        moment P τ u (a.val*γ) p ∂Clock.spaceTime T) := by
  obtain ⟨I,hi,he⟩ := h.smoothed T hr x
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (jump_estimate h (good_onTime hr x) hi T hτ hq hqa hc)
  filter_upwards [ae_restrict_of_ae he] with ω hw
  rw [hw,add_sub_cancel_left]

theorem jump_good_sub {f g : Test} (hf : Good f) (hg : Good g) : Good (f-g) := by
  obtain ⟨hm,B,hB⟩ := hf
  obtain ⟨hn,C,hC⟩ := hg
  exact ⟨hm.sub hn, B+C,fun z => (norm_sub_le _ _).trans (add_le_add (hB z) (hC z))⟩

theorem jump_smoothed_sub_estimate (h : Shift.JumpEvolution D γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x y : ℝ) (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : 1 ≤ q) (hqa : q < a.val) (hc : 0 < c) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |((evolve (X T ω) (r - T) x - evolve (X T ω) (r - T) y) -
        (evolve (ξ ω) r x - evolve (ξ ω) r y)) / c| ^ q ∂P) ≤
      jumpConstant a q * (1 + ∫⁻ p,
        ENNReal.ofReal |(onTime T (MildKernel.φ r x) - onTime T (MildKernel.φ r y))
          (p.1.toNNReal,p.2) / c| ^ a.val *
        moment P τ u (a.val*γ) p ∂Clock.spaceTime T) := by
  obtain ⟨I,hi,he⟩ := jump_smoothed_sub h T hr x y
  have hg := jump_good_sub (good_onTime hr x) (good_onTime hr y)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (jump_estimate h hg hi T hτ hq hqa hc)
  filter_upwards [ae_restrict_of_ae he] with ω hw
  rw [hw,add_sub_cancel_left]

end Unified.Regular
#print axioms Unified.Regular.jump_moment
#print axioms Unified.Regular.jump_estimate
#print axioms Unified.Regular.jump_smoothed_sub
#print axioms Unified.Regular.jump_smoothed_estimate
#print axioms Unified.Regular.jump_smoothed_sub_estimate
