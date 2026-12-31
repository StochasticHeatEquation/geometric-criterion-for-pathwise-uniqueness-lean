import Unified.Theory11.Flow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Unified.Theory11

/-- The actual small-mark second moment tends to zero, without a rate
assumption on a decreasing lower cutoff. -/
theorem small_second_limit (α : Stable.Index) {ε : ℕ → ℝ}
    (hp : ∀ n, 0 < ε n) (ha : Antitone ε) (hz : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in Ioo 0 (ε n), z ^ 2 ∂Stable.marks α) atTop (𝓝 0) := by
  have empty : (⋂ n, Ioo 0 (ε n)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    have hpos := (mem_iInter.mp h 0).1
    obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hpos)).exists
    exact hn.not_ge (mem_iInter.mp h n).2.le
  have h := tendsto_setIntegral_of_antitone
    (s := fun n => Ioo 0 (ε n)) (fun _ => measurableSet_Ioo)
    (fun _ _ h => Ioo_subset_Ioo le_rfl (ha h)) ⟨0,Stable.small_square α (hp 0)⟩
  simpa only [empty, setIntegral_empty] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma error_subsequence (α : Stable.Index) {ε : ℕ → ℝ}
    (hp : ∀ n, 0 < ε n) (ha : Antitone ε) (hz : Tendsto ε atTop (𝓝 0))
    {E : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (E n) μ) (C : ℝ)
    (hb : ∀ n, (∫ ω, ‖E n ω‖ ∂μ) ≤ C * ∫ z in Ioo 0 (ε n), z ^ 2 ∂Stable.marks α) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => E (k n) ω) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => ∫ ω, ‖E n ω‖ ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => C * ∫ z in Ioo 0 (ε n), z ^ 2 ∂Stable.marks α)
        atTop (𝓝 0) by simpa using (small_second_limit α hp ha hz).const_mul C)
    · exact fun _ => integral_nonneg (fun _ => norm_nonneg _)
    · exact hb
  have hμ : TendstoInMeasure μ E atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [ENNReal.ofReal_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, sub_zero, eLpNorm_one_eq_lintegral_eNorm
      (hi n).aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
  exact hμ.exists_seq_tendsto_ae

lemma order_limit {x y e : ℕ → ℝ} {a b : ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, x n ≤ y n ∧ (x n - a)^2 ≤ e n ∧ (y n - b)^2 ≤ e n) : a ≤ b := by
  by_contra! hba
  have hp : 0 < ((a - b) / 2)^2 := by
    have : 0 < a - b := sub_pos.mpr hba
    positivity
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hp)).exists
  change e n < ((a - b) / 2)^2 at hn
  obtain ⟨ho,hx,hy⟩ := h n
  rcases le_total (x n) ((a+b)/2) with hmid | hmid
  · nlinarith [sq_nonneg (x n - (a+b)/2), mul_nonneg (sub_nonneg.mpr hmid)
      (sub_nonneg.mpr hba.le)]
  · have hh := hmid.trans ho
    nlinarith [sq_nonneg (y n - (a+b)/2), mul_nonneg (sub_nonneg.mpr hh)
      (sub_nonneg.mpr hba.le)]

variable {D : Finset ℤ}

/-- Conditional passage to a fixed upper cap. The error bound is an input,
not a construction of the cap SDE. One exceptional set works for all times. -/
theorem cap_order_of_maximal_estimate (P : Model D) (α : Stable.Index)
    {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (ha : Antitone ε) (hz : Tendsto ε atTop (𝓝 0))
    {E : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (E n) μ) (C : ℝ)
    (hb : ∀ n, (∫ ω, ‖E n ω‖ ∂μ) ≤ C * ∫ z in Ioo 0 (ε n), z ^ 2 ∂Stable.marks α)
    (s t : Ω → ℝ) (a b : Ω → State D) (X Y : Ω → ℝ → State D)
    (hab : ∀ᵐ ω ∂μ, a ω ≤ b ω)
    (approx : ∀ n, ∀ᵐ ω ∂μ, ∃ (ms : List (Mark D)) (x y : ℝ → State D),
      Follows P (compensation α (ε n)) (t ω) x ms (s ω) (a ω) ∧
      Follows P (compensation α (ε n)) (t ω) y ms (s ω) (b ω) ∧
      ∀ u ∈ Icc (s ω) (t ω), ∀ i,
        (x u i - X ω u i)^2 ≤ E n ω ∧ (y u i - Y ω u i)^2 ≤ E n ω) :
    ∀ᵐ ω ∂μ, ∀ u ∈ Icc (s ω) (t ω), X ω u ≤ Y ω u ∧ (0 ≤ a ω → 0 ≤ X ω u) := by
  obtain ⟨k,_,hk⟩ := error_subsequence α hp ha hz hi C hb
  filter_upwards [hk,hab,ae_all_iff.mpr approx] with ω he hstart h
  choose ms x y hx hy herr using h
  intro u hu
  have compare (n) := cell_cutoff_order (compensation_nonneg α (hp n))
    (hx n) (hy n) hstart u hu
  constructor
  · intro i
    exact order_limit (x := fun n => x (k n) u i) (y := fun n => y (k n) u i) he
      (fun n => ⟨(compare (k n)).1 i, herr (k n) u hu i⟩)
  · intro hpos i
    apply order_limit (x := fun _ => 0) (y := fun n => x (k n) u i) he
    intro n
    have hxi := (herr (k n) u hu i).1
    exact ⟨(compare (k n)).2 hpos i, by simpa using (sq_nonneg _).trans hxi, hxi⟩

#print axioms cap_order_of_maximal_estimate
end Unified.Theory11
