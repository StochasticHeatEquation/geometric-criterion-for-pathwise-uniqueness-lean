import Unified.ManyLog.Gain

/-! L02 can supply ordinary real limsups. Fixed-scale boundedness is
proved on the actual bracket before applying the real limsup lemma. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
universe u₁
variable {α γ : ℝ} (d : Data α γ) (w : Windows)

theorem sample_le_one (p : Pair.{u₁} α γ) (i l : ℕ) : w.sample d p i l ≤ 1 := by
  let _ := p.law_probability d.admissible
  have bound (t x : ℝ) : ‖∫ ω, w.S d p i l t x ω ∂p.Q‖ ≤ (1:ℝ) := by
    have h : ∀ᵐ ω ∂p.Q, ‖w.S d p i l t x ω‖ ≤ (1:ℝ) := by
      filter_upwards [p.pi_bounds d.admissible (w.time d i l t) x (w.R*w.r i/4)]
        with ω hω
      by_cases h : ω ∈ w.E p i t x ∩ w.G d p i l t x
      · rw [Windows.S,indicator_of_mem h,Real.norm_of_nonneg hω.1]
        exact hω.2
      simp [Windows.S,h]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h
  have atTime (t : ℝ) :
      ‖∫ x in Icc (-2:ℝ) 2, ∫ ω, w.S d p i l t x ω ∂p.Q‖ ≤ (4:ℝ) := by
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (fun x _ => bound t x)).trans ?_
    rw [Real.volume_real_Icc]
    norm_num
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  unfold Windows.sample Windows.bracket Windows.slab
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun t _ => atTime t)).trans ?_
  rw [Real.volume_real_Icc]
  norm_num

theorem values_bounded (p : ℕ → Pair.{u₁} α γ) (i : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (w.values d p i) := by
  refine ⟨((w.J d i:ℝ) * w.η d i)⁻¹ * (w.J d i:ℝ),
    show ∀ᶠ n in atTop, w.values d p i n ≤ _ from Eventually.of_forall ?_⟩
  intro n
  have hp := w.eta_positive d i
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ ((w.J d i:ℝ) * w.η d i)⁻¹)
  calc
    _ ≤ ∑ _l ∈ Finset.range (w.J d i), (1:ℝ) :=
      Finset.sum_le_sum fun l _ => sample_le_one d w (p n) i l
    _ = _ := by simp

theorem upper_real (p : ℕ → Pair.{u₁} α γ)
    (h : Tendsto (fun i => limsup (w.values d p i) atTop) atTop (𝓝 0)) :
    Upper (w.values d p) := by
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
  exact eventually_lt_of_limsup_lt hi (values_bounded d w p i)

end Unified.ManyLog
