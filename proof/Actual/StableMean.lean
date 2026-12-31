import Actual.TailL1
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Stable
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {T : ℝ≥0}
    {α : Stable.Index} {D : MarkedPRM α P F} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ}

open Unified.BridgeScale

/-- A finite mean amplitude clock suffices for a centered terminal integral.
Canonical compensated approximants are true martingales. Their errors have
a uniform integrable tail by the stable cost calculation. -/
theorem jump_mean (hp : Tail.Pred F H)
    (he : (∫⁻ ω, Tail.clock α.val 0 T H ω ∂P) ≠ ∞)
    (hi : Compensated D (markedSlice (fun ω s y => H s ω y) 0 T univ) M)
    (hm : Measurable (M T)) : (∫ ω, M T ω ∂P) = 0 := by
  let g := markedSlice (fun ω s y => H s ω y) 0 T univ
  let v := trunc (exhaustion α) Nat.cast g
  have ha : Approx α F g v := canonical hi.predictable α
  have m' (n : ℕ) := simple_mean D (ha.finite n) T
  let B := 25 * (4 * (BridgeScale.C α * ∫⁻ ω, Tail.clock α.val 0 T H ω ∂P))
  have hb : B ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (C_lt_top α).ne he))
  let Y (n : ℕ) (ω : Ω) := D.value (v n) T ω - M T ω
  have hy (n : ℕ) : Measurable (Y n) := ((D.value_adapted (ha.finite n)).measurable (i:=T)).sub hm
  have hy' (l : ℝ) (hl : 0 < l) : Tendsto (fun n => P {ω | l < |Y n ω|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.canonical_iff g M).mpr hi.isIntegral T l hl) (fun _ => zero_le) ?_
    exact fun _ => measure_mono fun _ hw => ⟨T,le_rfl,hw⟩
  have bound (n) (l : ℝ) (hl : 0 < l) :
      P {ω | l < |Y n ω|} ≤ B / ENNReal.ofReal (l^α.val) := by
    have hj := (simple_comp D (ha.finite n)).sub hi
    refine (measure_mono (fun ω hw => show ∃ t ≤ T, l < |(D.value (v n) - M) t ω| from
      ⟨T,le_rfl,hw⟩)).trans ((hj.isIntegral.tail hj.predictable T hl).trans ?_)
    have hn := ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl α.val)).ne'
    simp only [B,div_eq_mul_inv,mul_assoc]
    apply mul_le_mul_right
    rw [← lintegral_mul_const' _ _ hn,← lintegral_const_mul' _ _ (C_lt_top α).ne,
      ← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro ω
    have hx := spent_slice_le (a:=α) (H:=fun ω s y => H s ω y) hp univ 0 T ω hl
    rw [amplitudeClock_eq,div_eq_mul_inv] at hx
    refine (min_le_right ..).trans (le_trans ?_ (mul_le_mul_right hx 4))
    rw [spent,spent,← lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
    apply lintegral_mono
    intro p
    change Stable.cost ((v n (ω,p) - g (ω,p))/l) ≤ 4 * Stable.cost (g (ω,p)/l)
    rw [sub_div]
    apply cost_diff _ le_rfl
    rw [abs_div,abs_div]
    exact div_le_div_of_nonneg_right (ha.dom n _) (abs_nonneg _)
  have hlim := tendsto_integral_of_L1 (M T) hm.aestronglyMeasurable
    (Eventually.of_forall (fun n => (m' n).1)) (tail_L1 α.property.1 hb hy hy' bound)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (m' n).2.symm))

end SHEClosed.Actual
