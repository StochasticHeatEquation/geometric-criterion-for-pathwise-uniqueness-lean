import Unified.Local20.CutEstimate

/-! Removing b_N on the same noise. Both fields are given mild solutions
here. Positivity of the compact equations is a separate input. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b X : Ω → Field} {Y : ℕ → Ω → Field} {S : Ω → Hilbert}
    {M : ℝ≥0 → Ω → Hilbert} {L : ℕ → ℝ≥0 → Ω → Hilbert}

def Positive (P : Measure Ω) (X : Ω → Field) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂slab, 0 ≤ X ω p

def negative (X : Ω → Field) (ω : Ω) (p : ℝ × ℝ) := max (-X ω p) 0

theorem positive_limit (p : Tail.Pred F (readField X))
    (hx : FiniteWeighted P 2 X) (hy : ∀ n, Positive P (Y n))
    (hd : ∀ n, FiniteWeighted P 2 (X - Y n))
    (ht : Tendsto (fun n => ∫ ω, normAt 2 (X - Y n) ω ∂P) atTop (𝓝 0)) :
    Positive P X := by
  have hn : Tail.Pred F (readField (negative X)) :=
    p.comp (f := fun r => max (-r) 0) (by fun_prop)
  have hm : ∀ᵐ ω ∂P, Measurable (negative X ω) :=
    hx.meas.mono fun _ h => h.neg.max measurable_const
  have he (n : ℕ) : ∀ᵐ ω ∂P, eLpNorm' (weight • negative X ω) 2 slab ≤
      eLpNorm' (weight • (X - Y n) ω) 2 slab := by
    filter_upwards [hy n] with ω h
    refine eLpNorm'_mono_ae (by norm_num) ?_
    filter_upwards [h] with q hq
    change ‖weight q * max (-X ω q) 0‖ ≤ ‖weight q * (X ω q - Y n ω q)‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs (X ω q - Y n ω q)]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [neg_le_abs (X ω q - Y n ω q)])
      (abs_nonneg _)) (norm_nonneg _)
  have hl (n : ℕ) : normAt 2 (negative X) ≤ᵐ[P] normAt 2 (X-Y n) := by
    filter_upwards [he n,(hd n).finite] with ω h hi using ENNReal.toReal_mono hi h
  have hnn (ω) : 0 ≤ normAt 2 (negative X) ω := wNorm_nonneg _ _
  have hi : Integrable (normAt 2 (negative X)) P := by
    refine (hd 0).integrable.mono' (weighted_norm_meas hn).aestronglyMeasurable ?_
    filter_upwards [hl 0] with ω hw
    rwa [Real.norm_of_nonneg (hnn ω)]
  have hz : (∫ ω, normAt 2 (negative X) ω ∂P) = 0 :=
    le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n =>
      integral_mono_ae hi (hd n).integrable (hl n))) (integral_nonneg hnn)
  have hz' := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hi).mp hz
  filter_upwards [hz',hm,he 0,(hd 0).finite] with ω h0 hmeas hle hfin
  have h1 := ne_top_of_le_ne_top hfin hle
  have h2 : eLpNorm' (weight • negative X ω) 2 slab = 0 := by
    change (eLpNorm' (weight • negative X ω) 2 slab).toReal = 0 at h0
    rw [← ENNReal.ofReal_toReal h1,h0,ENNReal.ofReal_zero]
  have h3 := ae_eq_zero_of_eLpNorm'_eq_zero (by norm_num)
    (measurable_weight.smul hmeas).aestronglyMeasurable h2
  filter_upwards [h3,slab_time_ae] with q hq htime
  change weight q * max (-X ω q) 0 = 0 at hq
  have h4 := (mul_eq_zero.mp hq).resolve_left (weight_pos htime.2 q.2).ne'
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq h4)

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_remove_cut {W : WhiteNoise P F}
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) (p : Tail.Pred F (readField X))
    (q : ∀ n, Tail.Pred F (readField (Y n)))
    (hx : FiniteWeighted P 2 X) (hy : ∀ n, FiniteWeighted P 2 (Y n))
    (hu : Mild P S M X) (hv : ∀ n, Mild P S (L n) (Y n))
    (hm : Tail.Walsh W e (driver_pred (linear_pred pb p))
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx) M)
    (hl : ∀ n, Tail.Walsh W e (driver_pred (linear_pred (cut_pred n pb) (q n)))
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le
        (cut_coeff n (threshold_pos _ _).le hb).1 (hy n)) (L n)) :
    Tendsto (fun n => ∫ ω, normAt 2 (X - Y n) ω ∂P) atTop (𝓝 0) ∧
      ((∀ n, Positive P (Y n)) → Positive P X) := by
  have ht : Tendsto (fun n => ∫ ω, normAt 2 (X - Y n) ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_mean p hx)
      (fun n => integral_nonneg fun _ => wNorm_nonneg _ _) ?_
    intro n
    exact cut_estimate n (by norm_num) le_rfl hb p (q n) hx (hy n) hu (hv n) hm.1 (hl n).1
      (walsh_sub_moment (linear_pred pb p) (linear_pred (cut_pred n pb) (q n)) hm (hl n))
  exact ⟨ht,fun h => positive_limit p hx h (fun n => mild_difference_finite hu (hv n)
    hx (hy n) ((hm.1 1).mono (F.le _) le_rfl) (((hl n).1 1).mono (F.le _) le_rfl)) ht⟩

theorem jump_remove_cut {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hb : Coefficient P (threshold α.val (stableCost α)) b)
    (pb : Tail.Pred F (readField b)) (p : Tail.Pred F (readField X))
    (q : ∀ n, Tail.Pred F (readField (Y n)))
    (hx : FiniteWeighted P 2 X) (hy : ∀ n, FiniteWeighted P 2 (Y n))
    (hu : Mild P S M X) (hv : ∀ n, Mild P S (L n) (Y n))
    (hm : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M)
    (hl : ∀ n, Tail.Jump e D (driver (linearInput (cut n b) (Y n))) 0 1 univ (L n)) :
    Tendsto (fun n => ∫ ω, normAt 2 (X - Y n) ω ∂P) atTop (𝓝 0) ∧
      ((∀ n, Positive P (Y n)) → Positive P X) := by
  have ht : Tendsto (fun n => ∫ ω, normAt 2 (X - Y n) ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_mean p hx)
      (fun n => integral_nonneg fun _ => wNorm_nonneg _ _) ?_
    intro n
    have f := linear_clock_finite α.property.1 α.property.2.le (threshold_pos _ _).le hb hx
    have g := linear_clock_finite α.property.1 α.property.2.le (threshold_pos _ _).le
      (cut_coeff n (threshold_pos _ _).le hb).1 (hy n)
    exact cut_estimate n α.property.1 α.property.2.le hb p (q n) hx (hy n) hu (hv n)
      hm.1 (hl n).1 (jump_sub_moment (linear_pred pb p)
        (linear_pred (cut_pred n pb) (q n)) f g hm (hl n))
  exact ⟨ht,fun h => positive_limit p hx h (fun n => mild_difference_finite hu (hv n)
    hx (hy n) ((hm.1 1).mono (F.le _) le_rfl) (((hl n).1 1).mono (F.le _) le_rfl)) ht⟩

end Unified.Local20

#check Unified.Local20.walsh_remove_cut
#check Unified.Local20.jump_remove_cut
#print axioms Unified.Local20.positive_limit
#print axioms Unified.Local20.walsh_remove_cut
#print axioms Unified.Local20.jump_remove_cut
