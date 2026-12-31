import Unified.DotTakeover.LocalizedAncestor.Grid

/-! Passing a pointwise fixed-grid error through the old-center integral.
Even the rates of the pointwise errors may depend on t and y. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000


/-- An explicit error sequence, with the quantifier over n inside the fixed grid. -/
def Lower (b : ℝ) (v : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, b - e n ≤ v n

theorem lower_of_error {b : ℝ} {v e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hv : ∀ᶠ n in atTop, b - e n ≤ v n) : Lower b v := by
  refine ⟨fun n => max 0 (e n),fun _ => le_max_left _ _,?_,?_⟩
  · simpa using (tendsto_const_nhds (x:=(0:ℝ))).max he
  filter_upwards [hv] with n hn
  exact (sub_le_sub_left (le_max_right _ _) _).trans hn

theorem deficit_zero {b : ℝ} {v : ℕ → ℝ} (h : Lower b v) :
    Tendsto (fun n => max 0 (b-v n)) atTop (𝓝 0) := by
  obtain ⟨e,hn,he,hv⟩ := h
  refine (tendsto_const_nhds (x:=(0:ℝ))).squeeze' he
    (Eventually.of_forall fun _ => le_max_left _ _) ?_
  filter_upwards [hv] with n h
  exact max_le (hn n) (by linarith only [h])

theorem integrated_lower {b : ℝ} (hb : 0 ≤ b) {f : ℕ → ℝ × ℝ → ℝ}
    (hi : ∀ n, Integrable (f n) (domain 1))
    (hn : ∀ n p, 0 ≤ f n p)
    (hp : ∀ t ∈ times, ∀ y : ℝ, |y| ≤ 1 → Lower b (fun n => f n (t,y))) :
    Lower (b/2) (fun n => ∫ p, f n p ∂domain 1) := by
  let g (n : ℕ) (p : ℝ × ℝ) := max 0 (b - f n p)
  have gm (n) : AEStronglyMeasurable (g n) (domain 1) :=
    (aemeasurable_const.max (aemeasurable_const.sub (hi n).aemeasurable)).aestronglyMeasurable
  have gb (n) : ∀ᵐ p ∂domain 1, ‖g n p‖ ≤ b := by
    filter_upwards with p
    unfold g
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hb (sub_le_self _ (hn n p))
  have gl : ∀ᵐ p ∂domain 1, Tendsto (fun n => g n p) atTop (𝓝 0) := by
    filter_upwards [in_domain] with p h
    exact deficit_zero (hp p.1 h.1 p.2 h.2)
  have hc : Tendsto (fun n => ∫ p, g n p ∂domain 1) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ:=domain 1)
      (f:=fun _ => (0:ℝ)) (fun _ => b) gm (integrable_const b) gb gl
  refine ⟨fun n => ∫ p, g n p ∂domain 1,fun n => integral_nonneg (fun _ => le_max_left _ _),hc,?_⟩
  filter_upwards with n
  have gi := Integrable.of_bound (gm n) b (gb n)
  have h : (∫ _p, b ∂domain 1) ≤ ∫ p, f n p + g n p ∂domain 1 := by
    refine integral_mono (integrable_const _) ((hi n).add gi) (fun p => ?_)
    exact (sub_le_iff_le_add'.mp (show b - f n p ≤ g n p from le_max_right _ _))
  rw [integral_const,domain_volume,smul_eq_mul,integral_add (hi n) gi] at h
  linarith only [h]

theorem transfer_lower {b A : ℝ} (hA : 0 < A) {f g : ℕ → ℝ}
    (hf : Lower b f) (h : ∀ n, f n ≤ A*g n) : Lower (b/A) g := by
  obtain ⟨e,hn,he,hv⟩ := hf
  refine ⟨fun n => e n/A,fun n => div_nonneg (hn n) hA.le,?_,?_⟩
  · simpa only [zero_div] using he.div_const A
  filter_upwards [hv] with n hv'
  rw [← sub_div,div_le_iff₀ hA,mul_comm]
  exact hv'.trans (h n)

end Unified.DotTakeover.LocalizedAncestor
