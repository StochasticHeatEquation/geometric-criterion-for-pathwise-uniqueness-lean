import Unified.HolderDriversBase

/-! Driver estimates before and after restricting the observation to an initial event. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Stable Mild Gaussian Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} {u : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {γ : ℝ} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {g : Test} {B : Set Ω}

theorem jump_clock_moment {H : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0}
    (hp : Tail.Pred F H)
    (hi : Compensated D (markedSlice (fun ω s y => H s ω y) 0 T univ) I)
    {q : ℝ} (hq : 1 ≤ q) (hqa : q < a.val) :
    (∫⁻ ω, ENNReal.ofReal |I T ω| ^ q ∂P) ≤
      jumpConstant a q * ∫⁻ ω, Tail.clock a.val 0 T H ω ^ (q/a.val) ∂P := by
  obtain ⟨J,hj,had,_⟩ := (D.exists_compensated_iff hi.predictable).mpr hi.localCost
  have he : (fun ω => ENNReal.ofReal |I T ω| ^ q) =ᵐ[P]
      (fun ω => ENNReal.ofReal |J T ω| ^ q) := by
    filter_upwards [hi.unique hj] with ω hw
    rw [hw T]
  rw [lintegral_congr_ae he]
  have hm : Measurable (fun ω => ENNReal.ofReal |J T ω|) :=
    (continuous_abs.measurable.comp (had.measurable (i := T))).ennreal_ofReal
  refine Tail.stable_tail (C := (maximalConstant a).toReal)
    hq hqa hm (hp.clock a.val 0 T) ?_
  · intro l hl
    have hx := hj.tail_stable (H := fun ω s y => H s ω y) hp MeasurableSet.univ (G := univ) MeasurableSet.univ hl
    simp only [univ_inter,Measure.restrict_univ,amplitudeClock_eq] at hx
    rw [ENNReal.ofReal_toReal (maximalConstant_finite a).ne]
    refine (measure_mono ?_).trans hx
    exact fun ω hw => ⟨T,le_rfl,lt_of_not_ge fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) hw⟩


theorem jump_cond_bound (h : JumpEvolution D γ ξ X u)
    (hB : MeasurableSet B) (hb : P B ≠ 0)
    (hτ : IsStoppingTime F τ) (hz : ∀ ω ∉ B, τ ω = 0)
    (hg : Good g) (hi : Compensated D (timeMarkField γ u g) I)
    (T : ℝ≥0) {q c : ℝ} (hq : 1 ≤ q) (hqa : q < a.val)
    {Y : Ω → ℝ} (hy : ∀ᵐ ω ∂P, Y ω = I T ω) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal |Y ω / c| ^ q ∂P[|B]) ≤
      jumpConstant a q * (1 + ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2) / c| ^ a.val *
        moment P[|B] τ u (a.val*γ) p ∂Clock.spaceTime T) := by
  let : IsProbabilityMeasure P[|B] := cond_isProbabilityMeasure hb
  have ha := zero_lt_one.trans a.property.1
  have hpos := div_pos (zero_lt_one.trans_le hq) ha
  have hu := h.paths.predictable
  have hm : Measurable (fun p => g p / c) := hg.1.div_const c
  obtain ⟨J,hj,he⟩ := jump_stop hu hm (jump_div hi c) T hτ
  have hp : Tail.Pred F (SheTheorem.stopField τ
      (Gaussian.integrand γ u (fun p => g p / c))) :=
    (Gaussian.predictable_integrand hu γ hm).stopField hτ
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1
  have hmom := jump_clock_moment hp hj hq hqa
  have hs := stopped_clock_mean (P := P[|B]) hu hτ hγ ha hm T
  rw [← hs]
  have hpow (x : ℝ≥0∞) : x ^ (q/a.val) ≤ 1 + x := by
    rcases le_total x 1 with hh|hh
    · exact (ENNReal.rpow_le_one hh hpos.le).trans le_self_add
    · have hx := ENNReal.rpow_le_rpow_of_exponent_le hh ((div_le_one ha).mpr hqa.le)
      rw [ENNReal.rpow_one] at hx
      exact hx.trans le_add_self
  have hbnd (A : Ω → ℝ≥0∞) :
      (∫⁻ ω, A ω ^ (q/a.val) ∂P[|B]) ≤ 1 + ∫⁻ ω, A ω ∂P[|B] := by
    refine (lintegral_mono (fun ω => hpow (A ω))).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine le_trans ?_ (mul_le_mul_right (hbnd _) _)
  apply cond_clock_bound hB hz ha hpos
  refine le_trans ?_ hmom
  refine le_trans ?_ (lintegral_mono' (μ := P.restrict {ω | (T : WithTop ℝ≥0) ≤ τ ω})
    Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (F.le _ _ (hτ.measurableSet_ge T)),ae_restrict_of_ae hy] with ω ht hw
  rw [hw,he ω ht]

theorem white_cond_bound (h : WhiteEvolution W γ ξ X u)
    (hB : MeasurableSet B) (hb : P B ≠ 0)
    (hτ : IsStoppingTime F τ) (hz : ∀ ω ∉ B, τ ω = 0)
    (hg : Good g) (hH : PredictableField F (integrand γ u g))
    (hL : LocallySquareIntegrable P (integrand γ u g))
    (T : ℝ≥0) {q c : ℝ} (hq : q = 2/γ) {K : ℝ≥0∞} (hK : K < ∞)
    (hk : (∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2)/c| ^ (2:ℝ) ∂Clock.spaceTime T) ≤ K)
    {Y : Ω → ℝ} (hy : ∀ᵐ ω ∂P, Y ω = Real.sqrt 2 * localIntegral W hH hL T ω) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω}, ENNReal.ofReal |Y ω / c| ^ q ∂P[|B]) ≤
      whiteConstant q K * (1 + ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2) / c| ^ (2:ℝ) *
        moment P[|B] τ u 2 p ∂Clock.spaceTime T) := by
  let : IsProbabilityMeasure P[|B] := cond_isProbabilityMeasure hb
  let w := white_input h
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hq' : 1 ≤ q := by rw [hq,le_div_iff₀ hγ]; linarith [h.admissible.2]
  have hd := good_quotient hg c
  have hp := predictable_integrand w.predictable γ hd.1
  have hl := w.testLocal hd
  have hm := white_moment W (hp.stopField hτ) (white_stop_local hl τ) T hq'
  have hb := white_clock_bound (P := P[|B]) w.predictable hτ hd.1 hγ h.admissible.2 hq T hK hk
  have he := mul_le_mul_right hb (ENNReal.ofReal (Tail.gaussConst q))
  rw [← mul_assoc] at he
  refine le_trans ?_ (he.trans (mul_le_mul_right le_add_self _))
  apply cond_clock_bound hB hz (by norm_num : (0:ℝ) < 2) (half_pos (zero_lt_one.trans_le hq'))
  refine le_trans ?_ hm
  refine le_trans ?_ (lintegral_mono' (μ := P.restrict {ω | (T : WithTop ℝ≥0) ≤ τ ω}) Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (F.le _ _ (hτ.measurableSet_ge T)),
    ae_restrict_of_ae (white_stop W hp hl T hτ),
    ae_restrict_of_ae (white_div w hg c T),ae_restrict_of_ae hy] with ω ht hs hv hw
  simp only [WhiteInput.noise,dite_eq_left hg,dite_eq_left hd] at hv
  rw [hw,← hv,hs ht]

end Unified.Regular
