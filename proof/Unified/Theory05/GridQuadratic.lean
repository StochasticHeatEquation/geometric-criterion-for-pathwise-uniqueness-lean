import Unified.Theory05.GridMesh

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {C : ℝ} (M : Mesh s t)

omit m in
theorem path_surplus {ω : Ω} (hq : Monotone (fun u => q u ω))
    (hb : ∀ u, |X u ω| ≤ C ∧ |q u ω| ≤ C)
    (k : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hx : ∀ i ≤ k, (diff X (M.p k i) (M.p k (i+1)) ω)^2 +
      diff q (M.p k i) (M.p k (i+1)) ω ≤ δ) :
    surplus (k+1) (row X q (M.p k) ω) ≤ δ^2/2 + 2*δ*(2*C) := by
  have hC := (abs_nonneg _).trans (hb t).2
  have hq' := M.telescope (fun u => q u ω) k
  refine surplus_bound (a := fun i => diff q (M.p k i) (M.p k (i+1)) ω)
    hd (by positivity) (hq'.trans_le ?_) ?_
  · linarith [(abs_le.mp (hb t).2).2,(abs_le.mp (hb s).2).1]
  intro i hi
  have h0 : 0 ≤ diff q (M.p k i) (M.p k (i+1)) ω := sub_nonneg.mpr (hq (M.mono k (Nat.le_succ i)))
  unfold row err
  have h1 := hx i (Nat.lt_succ_iff.mp hi)
  have h2 := sq_nonneg (diff X (M.p k i) (M.p k (i+1)) ω)
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

def R (X q : ℝ≥0 → Ω → ℝ) (M : Mesh s t) (k : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range (k+1), row X q (M.p k) ω i

variable [IsProbabilityMeasure P]

theorem quadratic_limit (h : Bounded X q F P C) :
    Tendsto (fun k => ∫ ω, (R X q M k ω)^2 ∂P) atTop (𝓝 0) := by
  let U k ω := surplus (k+1) (row X q (M.p k) ω)
  let B := (2*C)^2+2*C
  have hc := h.pos
  have hu : Tendsto (fun k => ∫ ω, U k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ => B^2/2+2*B*(2*C))
      (fun k => ?_) (integrable_const _) ?_ ?_
    · have hm (i) : Measurable (fun ω => row X q (M.p k) ω i) :=
        (err_meas h (M.mono k (Nat.le_succ i))).mono (F.le _) le_rfl
      exact (measurable_const.max ((Finset.measurable_fun_sum _ fun i _ =>
        (hm i).pow_const 2).sub ((Finset.measurable_fun_sum _ fun i _ => hm i).pow_const 2
          |>.div_const 2))).aestronglyMeasurable
    · intro k
      filter_upwards [h.paths] with ω hw
      rw [Real.norm_of_nonneg (show 0 ≤ U k ω from le_max_left ..)]
      refine path_surplus M hw.2.2.1 hw.2.2.2 k (by unfold B; positivity) ?_
      intro i hi
      have hh (a b) : |X a ω - X b ω| ≤ 2*C :=
        (abs_sub ..).trans ((add_le_add (hw.2.2.2 a).1 (hw.2.2.2 b).1).trans_eq (two_mul _).symm)
      unfold diff
      exact add_le_add (sq_le_sq.mpr ((hh _ _).trans (le_abs_self _))) (by
        linarith [(abs_le.mp (hw.2.2.2 (M.p k (i+1))).2).2,(abs_le.mp (hw.2.2.2 (M.p k i)).2).1])
    · filter_upwards [h.paths] with ω hw
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hl : Tendsto (fun δ : ℝ => δ^2/2+2*δ*(2*C)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show Continuous (fun δ : ℝ => δ^2/2+2*δ*(2*C)) by fun_prop).continuousWithinAt
          (x := 0) (s := Ioi 0) |>.tendsto
      have hd0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
      obtain ⟨δ,hd,hd'⟩ := (hd0.and (hl.eventually (gt_mem_nhds hε))).exists
      filter_upwards [M.small hw.1 (show 0 < Real.sqrt (δ/2) by positivity),
        M.small hw.2.1 (show 0 < δ/2 by positivity)] with k h1 h2
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ U k ω from le_max_left ..)]
      refine lt_of_le_of_lt (path_surplus M hw.2.2.1 hw.2.2.2 k hd.le ?_) hd'
      intro i hi
      have hh := sq_le_sq.mpr ((h1 i hi).le.trans (le_abs_self _))
      rw [Real.sq_sqrt (by positivity : 0 ≤ δ/2)] at hh
      unfold diff
      linarith [(le_abs_self _).trans (h2 i hi).le]
  have hl := hu.const_mul 2
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun k => (control h (M.mono k) (k+1)).2)

#print axioms quadratic_limit
end Theory05.Walsh.Grid
