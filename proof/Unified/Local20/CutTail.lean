import Unified.Local20.Comparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The spatial truncation b_N and the omitted part of a single
predictable field. No uniform spatial tail assumption on X_N. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Ω → Field}

def cut (n : ℕ) (X : Ω → Field) (ω : Ω) (p : ℝ × ℝ) :=
  if |p.2| ≤ (n:ℝ) then X ω p else 0

def outside (n : ℕ) (X : Ω → Field) (ω : Ω) (p : ℝ × ℝ) :=
  if |p.2| ≤ (n:ℝ) then 0 else X ω p

theorem cut_pred (n : ℕ) (p : Tail.Pred F (readField X)) :
    Tail.Pred F (readField (cut n X)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
    measurable_const) p measurable_const

theorem outside_pred (n : ℕ) (p : Tail.Pred F (readField X)) :
    Tail.Pred F (readField (outside n X)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
    measurable_const) measurable_const p

omit m in
theorem outside_meas (n : ℕ) {ω : Ω} (h : Measurable (X ω)) :
    Measurable (outside n X ω) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
    measurable_const) measurable_const h

omit m in
theorem outside_le (n : ℕ) (X : Ω → Field) (ω : Ω) :
    eLpNorm' (weight • outside n X ω) 2 slab ≤ eLpNorm' (weight • X ω) 2 slab := by
  refine eLpNorm'_mono_ae (by norm_num) (ae_of_all _ fun p => ?_)
  change ‖weight p * outside n X ω p‖ ≤ ‖weight p * X ω p‖
  unfold outside
  split <;> simp
  positivity

/-- Measurability on Ω follows from predictability, even if representatives
were extended differently at negative times. -/
theorem weighted_norm_meas (p : Tail.Pred F (readField X)) :
    Measurable (normAt 2 X) := by
  let g := fun q : Ω × ℝ × ℝ => weight q.2 * readField X q.2.1.toNNReal q.1 q.2.2
  have hg : Measurable g := (measurable_weight.comp measurable_snd).mul p.meas
  have hm := ((hg.eNorm.pow_const (2:ℝ)).lintegral_prod_right' (ν := slab)).pow_const
    ((1:ℝ)/2)
  convert hm.ennreal_toReal using 1
  funext ω
  symm
  unfold normAt wNorm eLpNorm'
  apply congrArg ENNReal.toReal
  apply congrArg (fun x : ℝ≥0∞ => x ^ ((1:ℝ)/2))
  apply lintegral_congr_ae
  filter_upwards [slab_time_ae] with q hq
  simp only [g,readField,Real.coe_toNNReal _ hq.1,Prod.mk.eta]
  rfl

theorem outside_finite (n : ℕ) (p : Tail.Pred F (readField X)) (hx : FiniteWeighted P 2 X) :
    FiniteWeighted P 2 (outside n X) := by
  refine ⟨hx.meas.mono fun _ h => outside_meas n h,?_,?_⟩
  · exact hx.finite.mono fun ω h => ne_top_of_le_ne_top h (outside_le n X ω)
  · refine hx.integrable.mono' (weighted_norm_meas (outside_pred n p)).aestronglyMeasurable ?_
    filter_upwards [hx.finite] with ω hw
    rw [Real.norm_of_nonneg (show 0 ≤ normAt 2 (outside n X) ω from wNorm_nonneg _ _)]
    exact ENNReal.toReal_mono hw (outside_le n X ω)

omit m in
private theorem tail_point {ω : Ω} (hm : Measurable (X ω))
    (hi : eLpNorm' (weight • X ω) 2 slab ≠ ∞) :
    Tendsto (fun n => normAt 2 (outside n X) ω) atTop (𝓝 0) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have ht := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top hp (lt_top_iff_ne_top.mpr hi)
  have h : Tendsto (fun n => ∫⁻ p, ‖(weight • outside n X ω) p‖ₑ ^ (2:ℝ) ∂slab)
      atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := slab)]
    refine tendsto_lintegral_of_dominated_convergence _ (fun n =>
      (measurable_weight.smul (outside_meas n hm)).eNorm.pow_const _) ?_ ht.ne ?_
    · intro n
      filter_upwards with p
      change ‖weight p * outside n X ω p‖ₑ ^ (2:ℝ) ≤ ‖weight p * X ω p‖ₑ ^ (2:ℝ)
      unfold outside
      split <;> simp [ENNReal.zero_rpow_of_pos hp]
    · filter_upwards with p
      obtain ⟨N,hN⟩ := exists_nat_gt |p.2|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh := hN.le.trans (Nat.cast_le.mpr hn)
      change (0:ℝ≥0∞) = ‖weight p * outside n X ω p‖ₑ ^ (2:ℝ)
      simp [outside,hh,ENNReal.zero_rpow_of_pos hp]
  have hg := h.ennrpow_const ((1:ℝ)/2)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hg
  simpa only [normAt,wNorm,eLpNorm',Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hg

theorem tail_mean (p : Tail.Pred F (readField X)) (hx : FiniteWeighted P 2 X) :
    Tendsto (fun n => ∫ ω, normAt 2 (outside n X) ω ∂P) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0:ℝ))
    (F := fun n => normAt 2 (outside n X)) (normAt 2 X)
    (fun n => (outside_finite n p hx).integrable.aestronglyMeasurable) hx.integrable
    (fun n => hx.finite.mono fun ω hi => by
      rw [Real.norm_of_nonneg (show 0 ≤ normAt 2 (outside n X) ω from wNorm_nonneg _ _)]
      exact ENNReal.toReal_mono hi (outside_le n X ω))
    ((hx.meas.and hx.finite).mono fun _ h => tail_point h.1 h.2)
  simpa using hh

end Unified.Local20

#check Unified.Local20.tail_mean
#print axioms Unified.Local20.weighted_norm_meas
#print axioms Unified.Local20.tail_mean
