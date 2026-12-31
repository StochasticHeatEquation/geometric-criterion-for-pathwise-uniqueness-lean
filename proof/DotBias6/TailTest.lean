import DotBias6.MarkBudget
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Unified.BridgeMax

/-! Conditional weak L² for Hilbert-valued trajectories. Adapted from
Local16.HilbertDoob, with the indicator inserted before the grid bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Q : Measure Ω} [IsProbabilityMeasure Q] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem conditional_doob {r : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[F r] B) {J : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hm : Martingale (fun t => J (min t T)) F Q)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (fun t => J t ω))
    (hi : Integrable (fun ω => ‖J T ω‖^2) Q) {ε : ℝ} (hε : 0 < ε) :
    Q (B ∩ {ω | ∃ t ∈ Icc r T, ε < ‖J t ω‖}) ≤
      ENNReal.ofReal (∫ ω in B, ‖J T ω‖^2 ∂Q) / ENNReal.ofReal ε ^ 2 := by
  let q := fun n => min (denseSeq ℝ≥0 n) T
  let u₀ := fun ω => ‖J T ω‖^2
  let u := B.indicator u₀
  have hmB := F.le r B hB
  have hi' : Integrable u Q := hi.indicator hmB
  have hn (ω) : |u ω| = u ω := by
    apply abs_of_nonneg
    by_cases h : ω ∈ B
    · rw [show u ω = u₀ ω from indicator_of_mem h _]
      exact sq_nonneg _
    · simp [u,h]
  have hj (n : ℕ) : ∀ᵐ ω ∂Q, r ≤ q n → ω ∈ B → ‖J (q n) ω‖^2 ≤ Q[u | F (q n)] ω := by
    have h := Integrable.norm_condExp_rpow_le (f := J T) (m := F (q n)) (μ := Q) (p := 2)
      (by norm_num) (by simpa [Real.rpow_two] using hi)
    simp only [Real.rpow_two] at h
    have he := hm.condExp_ae_eq (show q n ≤ T from min_le_right ..)
    simp only [min_self,min_eq_left (show q n ≤ T from min_le_right ..)] at he
    by_cases hq : r ≤ q n
    · have hk := condExp_indicator (μ := Q) (f := u₀) hi (F.mono hq _ hB)
      filter_upwards [h,he,hk] with ω hw hw' hw'' _ hω
      change ‖J (q n) ω‖^2 ≤ Q[B.indicator u₀ | F (q n)] ω
      rw [hw'',indicator_of_mem hω,← hw']
      exact hw
    · exact ae_of_all _ fun _ hFalse => (hq hFalse).elim
  let b : ℝ≥0 := ⟨ε^2,sq_nonneg ε⟩
  have hb := SheTheorem.doob_condExp_countableGrid (P := Q) (F := F) u hi' q T
    (fun _ => min_le_right ..) b
  simp_rw [hn] at hb
  rw [show u = B.indicator u₀ from rfl,integral_indicator hmB] at hb
  rw [← ENNReal.ofReal_pow hε.le,show ENNReal.ofReal (ε^2) = b from @ENNReal.ofReal_coe_nnreal b,
    ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.coe_ne_zero.mpr (show b ≠ 0 from ne_of_gt (by exact pow_pos hε 2))))
      (.inl ENNReal.coe_ne_top),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) zero_le) hb
  filter_upwards [hc,ae_all_iff.mpr hj] with ω hw hh
  rintro ⟨hBω,t,⟨hrt,ht⟩,hgt⟩
  have hx : ∀ᶠ r in 𝓝[>] t, ε < ‖J r ω‖ :=
    ((hw.isRightContinuous t).norm).eventually (lt_mem_nhds hgt)
  obtain ⟨r',hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r' from hr)
  have he : ε < ‖J (q n) ω‖ := by
    rcases ht.eq_or_lt with e|e
    · rw [show q n = t from (min_eq_right (e ▸ hn.le : T ≤ denseSeq ℝ≥0 n)).trans e.symm]
      exact hgt
    · exact hr' ⟨lt_min hn e,(min_le_left _ _).trans_lt hn'⟩
  exact ⟨n,(pow_le_pow_left₀ hε.le he.le 2).trans ((hh n (hrt.trans (le_min hn.le ht)) hBω).trans (le_abs_self _))⟩

/-- The residual stochastic inputs are an event-tested terminal energy,
a large jump count bound, and a pathwise finite variation bound.
I and J are already divided by the desired threshold. -/
theorem tail_test {r T : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[F r] B)
    {I J : ℝ≥0 → Ω → E} {bad : Set Ω} {w : ℝ≥0∞}
    (hm : Martingale (fun t => J (min t T)) F Q)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (fun t => J t ω))
    (hi : Integrable (fun ω => ‖J T ω‖^2) Q)
    (hsq : ENNReal.ofReal (∫ ω in B, ‖J T ω‖^2 ∂Q) ≤ w * Q B)
    (hbig : Q (B ∩ bad) ≤ w * Q B)
    (hvar : ∀ᵐ ω ∂Q, ω ∈ B → ω ∉ bad → ∀ t ∈ Icc r T,
      ENNReal.ofReal ‖I t ω - J t ω‖ ≤ 2 * w) :
    Q (B ∩ {ω | ∃ t ∈ Icc r T, 1 < ‖I t ω‖}) ≤ 5 * w * Q B := by
  by_cases h : 2*w ≤ ENNReal.ofReal (1/2)
  · let S := {ω | ∃ t ∈ Icc r T, (1:ℝ)/2 < ‖J t ω‖}
    have hh : Q (B ∩ S) ≤ 4 * (w * Q B) := by
      refine (conditional_doob hB hm hc hi (by norm_num : (0:ℝ) < 1/2)).trans ?_
      rw [div_eq_mul_inv,← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < (1/2)^2),
        show ENNReal.ofReal (((1:ℝ)/2)^2)⁻¹ = 4 by norm_num,mul_comm]
      exact mul_le_mul_right hsq _
    refine (measure_mono_ae (t := (B ∩ bad) ∪ (B ∩ S)) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hbig hh).trans (by
        exact le_of_eq (by ring))))
    filter_upwards [hvar] with ω hw
    rintro ⟨hω,t,ht,hgt⟩
    by_cases hb : ω ∈ bad
    · exact Or.inl ⟨hω,hb⟩
    have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).mp
      ((hw hω hb t ht).trans h)
    exact Or.inr ⟨hω,t,ht,by linarith [norm_le_norm_sub_add (I t ω) (J t ω)]⟩
  · have hle : 1 ≤ 5 * w := by
      calc
        (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1/2) := by
          rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        _ ≤ 2 * (2 * w) := mul_le_mul_right (le_of_not_ge h) _
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left (by norm_num) _
    exact (measure_mono inter_subset_left).trans (by simpa using mul_le_mul_left hle (Q B))

#check @conditional_doob
#check @tail_test
#print axioms conditional_doob
#print axioms tail_test
end DotBias6
