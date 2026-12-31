import Unified.Theory12.Free

/-! V8 free-cell-kernel-proof, statement 8d49d1e0cea52fcd5710219a1919aa65e12f5e8001dcf3233685dcaaccf4a871.
    The clock parameter is t/l². The embedded walk has two directions of
    weight 1/2. The right limit is over positive real meshes. -/

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
namespace Unified.Theory12.V8Cell

theorem free_cell_probability (l t x y : ℝ) :
    free l t x y =
      (∑' k : ℕ, exp (-(t/l^2)) * ((t/l^2)^k / k.factorial) *
        walk Set.univ k ⌊y/l⌋ ⌊x/l⌋) / l := rfl

theorem free_cell_rates (l : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    (step Set.univ f i - f i) / l^2 =
      (1 / (2*l^2)) * (f (i+1) - f i) + (1 / (2*l^2)) * (f (i-1) - f i) := by
  simp only [step, Set.mem_univ, ite_true]
  ring

theorem free_cell_kernel {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∀ l : ℝ, 0 < l →
      (∀ x, 0 ≤ free l t x y ∧ free l t x y ≤ cap 1 / √t) ∧
      Integrable (fun x => free l t x y) ∧ (∫ x, free l t x y) = 1) ∧
    (∀ x, Tendsto (fun l => free l t x y) (𝓝[>] 0) (𝓝 (heatKernel t (x-y)))) ∧
    Tendsto (fun l => ∫ x, |free l t x y - heatKernel t (x-y)|) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, fun x => free_real_limit ht x y, free_real_L1 ht y⟩
  intro l hl
  refine ⟨fun x => ⟨?_, free_uniform hl ht x y⟩,
    free_integrable_real hl ht y, free_mass_real hl ht y⟩
  exact div_nonneg (prob_nonneg (div_nonneg ht.le (sq_nonneg l)) Set.univ ⌊y/l⌋ ⌊x/l⌋) hl.le

end Unified.Theory12.V8Cell
