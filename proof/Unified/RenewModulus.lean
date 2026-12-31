import Unified.RenewCompact

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift

def LocalControl (n : ℕ) (b : ℝ≥0) (ζ : ℝ) (v : C(ℝ,ℝ≥0)) : Prop :=
  v 0 ≤ b ∧ ∀ x ∈ Icc (-(n:ℝ)) (n:ℝ), ∀ y ∈ Icc (-(n:ℝ)) (n:ℝ),
    dist (v x) (v y) ≤ (b:ℝ) * dist x y ^ ζ

theorem isClosed_control (n : ℕ) (b : ℝ≥0) (ζ : ℝ) :
    IsClosed {v : C(ℝ,ℝ≥0) | LocalControl n b ζ v} := by
  have he (x : ℝ) : Continuous (fun v : C(ℝ,ℝ≥0) => v x) := by fun_prop
  simp only [LocalControl, ofPred_and, ofPred_forall]
  exact (isClosed_le (he 0) continuous_const).inter (isClosed_iInter fun x =>
    isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le ((he x).dist (he y)) continuous_const)

theorem measurableSet_control (n : ℕ) (b : ℝ≥0) (ζ : ℝ) :
    MeasurableSet {v : C(ℝ,ℝ≥0) | LocalControl n b ζ v} :=
  (isClosed_control n b ζ).measurableSet

/-- The Hölder exponent may depend on the compact interval. -/
theorem compact_control (b : ℕ → ℝ≥0) {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) :
    IsCompact (closure {v : C(ℝ,ℝ≥0) | ∀ n, LocalControl n (b n) (ζ n) v}) := by
  apply compact_profile_closure
  · intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    obtain ⟨hl,hr⟩ := abs_lt.mp hn
    have hc : Continuous (fun y => (b n:ℝ) * dist x y ^ ζ n) :=
      continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
        fun _ => .inr (hζ n).le)
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have hs : (b n:ℝ) * dist x x ^ ζ n < ε := by simp [Real.zero_rpow (hζ n).ne',hε]
    filter_upwards [Icc_mem_nhds hl hr,(hc.tendsto x).eventually (gt_mem_nhds hs)]
      with y hy he v
    exact ((v.property n).2 x ⟨hl.le,hr.le⟩ y hy).trans_lt he
  · intro x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    refine ⟨((b n:ℝ) + (b n:ℝ) * dist x 0 ^ ζ n).toNNReal,fun v hv => ?_⟩
    have h := hv n
    have hx := h.2 x (abs_le.mp hn) 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩
    rw [NNReal.dist_eq] at hx
    apply NNReal.coe_le_coe.mp
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    linarith [NNReal.coe_le_coe.mpr h.1,(abs_le.mp hx).2]

theorem compact_control_set (b : ℕ → ℝ≥0) {ζ : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) :
    IsCompact {v : C(ℝ,ℝ≥0) | ∀ n, LocalControl n (b n) (ζ n) v} := by
  have hc : IsClosed {v : C(ℝ,ℝ≥0) | ∀ n, LocalControl n (b n) (ζ n) v} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_control n (b n) (ζ n)
  exact hc.closure_eq ▸ compact_control b hζ

end Unified.Shift
#print axioms Unified.Shift.measurableSet_control
#print axioms Unified.Shift.compact_control
#print axioms Unified.Shift.compact_control_set
