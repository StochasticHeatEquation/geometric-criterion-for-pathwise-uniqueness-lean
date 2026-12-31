import Unified.Local20.CutTail
import Unified.Local20.RawClock
import Unified.Local20.Operator

/-! Keep b fixed when subtracting. The input is X - 1_{[-n,n]} Y.
On the omitted set it is X, not the moving approximation Y. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b X Y : Ω → Field} {B a k : ℝ} {S : Ω → Hilbert}
    {M L : ℝ≥0 → Ω → Hilbert}

omit m in
theorem cut_meas (n : ℕ) {ω : Ω} (h : Measurable (X ω)) :
    Measurable (cut n X ω) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
    measurable_const) h measurable_const

theorem cut_coeff (n : ℕ) (hB : 0 ≤ B) (hb : Coefficient P B b) :
    Coefficient P B (cut n b) ∧ Supported P (n:ℝ) (cut n b) := by
  refine ⟨⟨hb.meas.mono fun _ h => cut_meas n h,?_⟩,?_⟩
  · filter_upwards [hb.bound] with ω hw
    filter_upwards [hw] with p hp
    unfold cut
    split
    · exact hp
    · exact ⟨le_rfl,hB⟩
  · exact ae_of_all _ fun _ => ae_of_all _ fun _ h => ite_eq_right (not_le.mpr h)

omit m in
theorem cut_sub (n : ℕ) (b X Y : Ω → Field) :
    linearInput b X - linearInput (cut n b) Y = linearInput b (X - cut n Y) := by
  funext ω p
  change b ω p * X ω p - cut n b ω p * Y ω p =
    b ω p * (X ω p - cut n Y ω p)
  unfold cut
  split <;> ring

omit m in
private theorem cut_bound (n : ℕ) {ω : Ω} (h : Measurable ((X-Y) ω))
    (hm : Measurable (X ω)) :
    eLpNorm' (weight • (X - cut n Y) ω) 2 slab ≤
      eLpNorm' (weight • (X-Y) ω) 2 slab + eLpNorm' (weight • outside n X ω) 2 slab := by
  have he : weight • (X - cut n Y) ω =
      weight • cut n (X-Y) ω + weight • outside n X ω := by
    funext p
    change weight p * (X ω p - cut n Y ω p) =
      weight p * cut n (X-Y) ω p + weight p * outside n X ω p
    unfold cut outside
    split <;> simp
  rw [he]
  refine (eLpNorm'_add_le (measurable_weight.smul (cut_meas n h)).aestronglyMeasurable
    (measurable_weight.smul (outside_meas n hm)).aestronglyMeasurable
    (by norm_num : (1:ℝ) ≤ 2)).trans (add_le_add ?_ le_rfl)
  refine eLpNorm'_mono_ae (by norm_num) (ae_of_all _ fun p => ?_)
  change ‖weight p * cut n (X-Y) ω p‖ ≤ ‖weight p * (X-Y) ω p‖
  unfold cut
  split <;> simp
  positivity


private theorem defect (n : ℕ) (p : Tail.Pred F (readField X))
    (q : Tail.Pred F (readField Y)) (hx : FiniteWeighted P 2 X)
    (hy : FiniteWeighted P 2 Y) (hd : FiniteWeighted P 2 (X-Y)) :
    FiniteWeighted P 2 (X - cut n Y) ∧
    ∀ᵐ ω ∂P, normAt 2 (X - cut n Y) ω ≤
      normAt 2 (X-Y) ω + normAt 2 (outside n X) ω := by
  have ho := outside_finite n p hx
  have hm : Tail.Pred F (readField (X - cut n Y)) := by
    have hq := cut_pred n q
    unfold Tail.Pred at *
    exact p.sub hq
  have ha : ∀ᵐ ω ∂P, normAt 2 (X - cut n Y) ω ≤
      normAt 2 (X-Y) ω + normAt 2 (outside n X) ω := by
    filter_upwards [hd.meas,hx.meas,hd.finite,ho.finite] with ω h h' hi hj
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi,hj⟩)
      (cut_bound (X := X) (Y := Y) n h h')
    rw [ENNReal.toReal_add hi hj] at hh
    exact hh
  refine ⟨⟨?_,?_,?_⟩,ha⟩
  · filter_upwards [hx.meas,hy.meas] with ω h g using h.sub (cut_meas n g)
  · filter_upwards [hd.meas,hx.meas,hd.finite,ho.finite] with ω h h' hi hj
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hi,hj⟩) (cut_bound n h h')
  · refine (hd.integrable.add ho.integrable).mono'
      (weighted_norm_meas hm).aestronglyMeasurable ?_
    filter_upwards [ha] with ω h
    rw [Real.norm_of_nonneg (show 0 ≤ normAt 2 (X - cut n Y) ω from wNorm_nonneg _ _)]
    exact h

theorem cut_estimate (n : ℕ) (ha : 1 < a) (ha' : a ≤ 2)
    (hb : Coefficient P (threshold a k) b) (p : Tail.Pred F (readField X))
    (q : Tail.Pred F (readField Y)) (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (hu : Mild P S M X) (hv : Mild P S L Y) (hm : Adapted F M) (hl : Adapted F L)
    (hj : (∀ᵐ ω ∂P, Measurable ((linearInput b X - linearInput (cut n b) Y) ω)) →
      (∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (linearInput b X - linearInput (cut n b) Y)) ω ≠ ∞) →
      Moment P (F 0) a k (linearInput b X - linearInput (cut n b) Y) (M 1 - L 1)) :
    (∫ ω, normAt 2 (X-Y) ω ∂P) ≤ ∫ ω, normAt 2 (outside n X) ω ∂P := by
  have hm' := (hm 1).mono (F.le _) le_rfl
  have hl' := (hl 1).mono (F.le _) le_rfl
  have hd := mild_difference_finite hu hv hx hy hm' hl'
  obtain ⟨hf,he⟩ := defect n p q hx hy hd
  rw [cut_sub] at hj
  have hg : ∀ᵐ ω ∂P, Measurable (linearInput b (X - cut n Y) ω) := by
    filter_upwards [hb.meas,hf.meas] with ω hw hh using hw.mul hh
  have hk := hj hg (linear_clock_finite ha ha' (threshold_pos _ _).le hb hf)
  have ht := (linear_half ha ha' hb hf hk (hm'.sub hl')).2 univ MeasurableSet.univ
  rw [Measure.restrict_univ] at ht
  have hu' : (fun ω => ‖(M 1 - L 1) ω‖) =ᵐ[P] normAt 2 (X-Y) := by
    filter_upwards [mild_sub hu hv] with ω hw
    simpa only [toReal_eNorm,normAt,wNorm] using congrArg ENNReal.toReal (weighted_two_norm hw)
  rw [integral_congr_ae hu'] at ht
  have ho := outside_finite n p hx
  have hi := integral_mono_ae hf.integrable (hd.integrable.add ho.integrable) he
  simp only [Pi.add_apply] at hi
  rw [integral_add hd.integrable ho.integrable] at hi
  linarith

end Unified.Local20

#check Unified.Local20.cut_estimate
#print axioms Unified.Local20.cut_estimate
