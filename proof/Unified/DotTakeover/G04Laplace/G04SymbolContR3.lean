import Unified.DotTakeover.G04Laplace.G04GridDualRateR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
namespace G04.Dual

theorem rem_le_self {x : ℝ} (hx : 0 ≤ x) : rem x ≤ x := by
  unfold rem
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

/-- The actual finite-cutoff physical symbol is continuous on nonnegative
arguments. Clipping only gives a globally measurable representative. -/
theorem symbol_clipped_cont (b : Branch) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun x : ℝ => b.symbol ε (max x 0)) := by
  cases b with
  | linear => exact continuous_id.max continuous_const
  | stable j =>
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (fun y : ℝ => ∫ z, rem (max y 0*z) ∂(Branch.stable j).rate ε) x
    have hfirst := ((Branch.stable j).first he).1
    let ν := (Branch.stable j).rate ε
    have hν : ∀ᵐ z ∂ν, 0 ≤ z := by
      unfold ν Branch.rate
      filter_upwards [ae_restrict_mem (μ:=Stable.marks j) measurableSet_Ici] with z hz
      exact he.le.trans hz
    apply continuousAt_of_dominated (F:=fun y z => rem (max y 0*z))
      (bound:=fun z => (|x|+1)*z)
    · exact Eventually.of_forall fun y => by
        unfold rem
        fun_prop
    · have hevent : ∀ᶠ y in 𝓝 x, max y 0 ≤ |x|+1 := by
        have h : ContinuousAt (fun y : ℝ => max y 0) x := (continuous_id.max (continuous_const (y:=(0:ℝ)))).continuousAt
        have hx : max x 0 < |x|+1 := max_lt_iff.mpr ⟨(le_abs_self x).trans_lt (by linarith),
          by linarith [abs_nonneg x]⟩
        exact (h.eventually (gt_mem_nhds hx)).mono fun y hy => hy.le
      filter_upwards [hevent] with y hy
      filter_upwards [hν] with z hz
      rw [Real.norm_of_nonneg (rem_nonneg _)]
      exact (rem_le_self (mul_nonneg (le_max_right _ _) hz)).trans (mul_le_mul_of_nonneg_right hy hz)
    · exact hfirst.const_mul _
    · filter_upwards with z
      unfold rem
      fun_prop

theorem symbol_clipped_meas (b : Branch) {ε : ℝ} (he : 0 < ε) :
    Measurable (fun x : ℝ => b.symbol ε (max x 0)) := (symbol_clipped_cont b he).measurable

theorem symbol_cont_on (b : Branch) {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (b.symbol ε) (Ici 0) := by
  apply (symbol_clipped_cont b he).continuousOn.congr
  intro x hx
  change b.symbol ε x = b.symbol ε (max x 0)
  rw [max_eq_left hx]

end G04.Dual
#print axioms G04.Dual.symbol_clipped_cont
#print axioms G04.Dual.symbol_cont_on
