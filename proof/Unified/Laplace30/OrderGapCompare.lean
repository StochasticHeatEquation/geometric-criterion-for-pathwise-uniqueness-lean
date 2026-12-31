import Unified.Laplace30.OrderGapHeat

/-! Comparison on the actual n-grid with arbitrary locally bounded
integral subsolutions. There is no path regularity premise on u. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock)
open Theory12 (sites semigroup)
open Theory12.DC30 (sliceClock massOp)
set_option maxHeartbeats 450000

theorem compare {n : ℕ} (hn : 0 < n) (u : ℝ≥0 → sites n → ℝ)
    (hb : ∀ T : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, ∀ i, |u s i| ≤ B)
    (hu : ∀ i (s t : ℝ≥0), s ≤ t →
      Integrable (fun r => (massOp n *ᵥ u r) i) (sliceClock s t) ∧
      u t i - u s i ≤ ∫ r in Ioc s t, (massOp n *ᵥ u r) i ∂clock)
    (t : ℝ≥0) (i : sites n) : u t i ≤ (semigroup n t *ᵥ u 0) i := by
  let V (r : ℝ≥0) := exactHeat (u 0) r
  let d (r : ℝ≥0) := u r - V r
  let f (j : sites n) (r : ℝ≥0) := (massOp n *ᵥ d r) j
  have hl : 0 < 1/(n:ℝ) := by positivity
  have hx : Subsolution d f (((1/(n:ℝ))^2)⁻¹) := by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · intro T
      obtain ⟨B,hB,hub⟩ := hb T
      have hv : Continuous V := (exact_cont (u 0)).comp NNReal.continuous_coe
      obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := T)).image hv.norm).bddAbove
      have hm (s : ℝ≥0) (hs : s ≤ T) : ‖V s‖ ≤ C := hC ⟨s,⟨bot_le,hs⟩,rfl⟩
      refine ⟨B+C,add_nonneg hB ((norm_nonneg _).trans (hm T le_rfl)),?_⟩
      intro s hs j
      simp only [d,Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add (hub s hs j)
        ((show |V s j| ≤ ‖V s‖ from norm_le_pi_norm (V s) j).trans (hm s hs)))
    · intro j a b hab
      obtain ⟨hi,he⟩ := hu j a b hab
      obtain ⟨hv,hev⟩ := exact_slice (u 0) j hab
      simp only [f,d,V,Matrix.mulVec_sub,Pi.sub_apply]
      refine ⟨hi.sub hv,?_⟩
      rw [integral_sub hi hv,← hev]
      linarith only [he]
    · exact fun r _ hb' hd' j => killed_drift (d r) hl hb' hd' j
  have h0 : ∀ j, d 0 j ≤ 0 := by simp [d,V,exact_zero]
  exact sub_nonpos.mp (hx.maximum h0 t i)

end Unified.Laplace30.DualOrder.Gap
