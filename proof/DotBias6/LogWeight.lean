import DotBias6.LogCell
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


variable [IsProbabilityMeasure P]
theorem abs_small {w : ℕ → Ω → ℝ} (hi : ∀ k, MemLp (w k) 2 P)
    (hl : Tendsto (fun k => ∫ ω, (w k ω)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, |w k ω| ∂P) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hl.eventually (gt_mem_nhds (sq_pos_of_pos he))] with k hk
  have hu := ((hi k).integrable (by norm_num)).abs
  have hv := (memLp_two_iff_integrable_sq (hi k).aestronglyMeasurable).mp (hi k)
  have h := integral_mono (μ:=P) (hu.const_mul (2*ε)) (hv.add (integrable_const (ε^2)))
    (show (fun ω => 2*ε*|w k ω|) ≤ (fun ω => (w k ω)^2 + ε^2) from fun ω => by
      dsimp
      nlinarith [sq_nonneg (|w k ω|-ε),sq_abs (w k ω)])
  simp only [Pi.add_apply,integral_const_mul,integral_add hv (integrable_const (ε^2)),
    integral_const,probReal_univ,one_smul] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*ε by positivity)
  linarith

theorem weighted_error (M : Mesh s t) (h : Bounded X q F P C)
    (z : ℝ≥0 → Ω → ℝ) (ha : Adapted F z) (hb : ∀ r, ∀ᵐ ω ∂P, |z r ω| ≤ D) :
    let w := fun k ω => M.total (fun u v => z u ω * err X q u v ω) k
    (∀ k, MemLp (w k) 2 P) ∧
    Tendsto (fun k => ∫ ω, |w k ω| ∂P) atTop (𝓝 0) := by
  intro w
  have hw k := rows (n:=k+1) (M.mono k) (fun i =>
    (error h (M.mono k (Nat.le_succ i))).mul (M.mono k (Nat.le_succ i)) (ha _) (hb _))
  have hi : ∀ k, MemLp (w k) 2 P := fun k => (hw k).1
  refine ⟨hi,abs_small hi ?_⟩
  have hl := (quadratic_limit M h).const_mul (D^2)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
  obtain ⟨_,hj,he⟩ := rows (n:=k+1) (M.mono k)
    (fun i => error h (M.mono k (Nat.le_succ i)))
  unfold w Mesh.total R row
  rw [(hw k).2.2,he,← integral_const_mul]
  refine integral_mono_ae (hw k).2.1 (hj.const_mul _) ?_
  filter_upwards [ae_all_iff.mpr (fun i => hb (M.p k i))] with ω hx
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hx i).trans (le_abs_self _))) (sq_nonneg _)
#print axioms weighted_error
end DotBias6.LogGrid
