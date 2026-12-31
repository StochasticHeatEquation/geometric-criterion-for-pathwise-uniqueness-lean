import DotBias6.LogCell
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


def Slope (q b z : ℝ≥0 → ℝ) : Prop :=
  ∀ s t, s ≤ t → ∀ ε : ℝ, 0 ≤ ε →
    (∀ r ∈ Icc s t, |z r - z s| ≤ ε) →
    |z s * (q t - q s) - (b t - b s)| ≤ ε * (q t - q s)

def gap (q b z w : ℝ≥0 → Ω → ℝ) (u v : ℝ≥0) (ω : Ω) :=
  w u ω * (z u ω * diff q u v ω - diff b u v ω)

def sumGap (M : Mesh s t) (q b z w : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  M.total (fun u v => gap q b z w u v ω) k

omit m in
theorem sum_bound_gap (M : Mesh s t) {ω : Ω} {z w : ℝ≥0 → Ω → ℝ}
    (hs : Slope (fun r => q r ω) (fun r => b r ω) (fun r => z r ω))
    (hw : ∀ r, |w r ω| ≤ D) (k : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hz : ∀ i ≤ k, ∀ r ∈ Icc (M.p k i) (M.p k (i+1)), |z r ω - z (M.p k i) ω| ≤ ε) :
    |sumGap M q b z w k ω| ≤ D * (ε * (q t ω - q s ω)) := by
  rw [← M.telescope (fun r => q r ω) k]
  unfold sumGap Mesh.total gap diff
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [abs_mul]
  exact mul_le_mul (hw _) (hs _ _ (M.mono k (Nat.le_succ i)) ε he
    (hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (abs_nonneg _) ((abs_nonneg _).trans (hw t))

omit m in
theorem path_gap (M : Mesh s t) {ω : Ω} {z w : ℝ≥0 → Ω → ℝ}
    (hs : Slope (fun r => q r ω) (fun r => b r ω) (fun r => z r ω))
    (hw : ∀ r, |w r ω| ≤ D) (hz : Continuous (fun r => z r ω)) :
    Tendsto (fun k => sumGap M q b z w k ω) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hl : Tendsto (fun d : ℝ => D * (d * (q t ω - q s ω))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun d : ℝ => D * (d * (q t ω - q s ω))) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hd0 : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hd0.and (hl.eventually (gt_mem_nhds he))).exists
  filter_upwards [M.osc hz hd] with k hk
  rw [Real.dist_eq,sub_zero]
  exact (sum_bound_gap M hs hw k hd.le (fun i hi r hr => (hk i hi r hr).le)).trans_lt hd'

variable [IsProbabilityMeasure P]

theorem gap_limit (M : Mesh s t) (h : Bounded X q F P C) {z w : ℝ≥0 → Ω → ℝ}
    (hb : Adapted F b) (hz : Adapted F z) (hw : Adapted F w)
    (hD : 0 ≤ D) (ha : ∀ᵐ ω ∂P, Slope (fun r => q r ω) (fun r => b r ω) (fun r => z r ω) ∧
      Continuous (fun r => z r ω) ∧ ∀ r, |z r ω| ≤ D ∧ |w r ω| ≤ D) :
    (∀ k, Integrable (sumGap M q b z w k) P) ∧
    Tendsto (fun k => ∫ ω, |sumGap M q b z w k ω| ∂P) atTop (𝓝 0) := by
  have hm (k) : Measurable (sumGap M q b z w k) := by
    unfold sumGap Mesh.total gap diff
    have m' {u : ℝ≥0 → Ω → ℝ} (hu : Adapted F u) (r) : Measurable (u r) :=
      (hu r).mono (F.le _) le_rfl
    exact Finset.measurable_fun_sum _ fun _ _ =>
      (m' hw _).mul (((m' hz _).mul ((m' h.meas _).sub (m' h.meas _))).sub
        ((m' hb _).sub (m' hb _)))
  have hg (k) : ∀ᵐ ω ∂P, ‖sumGap M q b z w k ω‖ ≤ D * ((D+D) * (C+C)) := by
    filter_upwards [ha,h.paths] with ω H hq
    rw [Real.norm_eq_abs]
    refine (sum_bound_gap M H.1 (fun r => (H.2.2 r).2) k (add_nonneg hD hD)
      (fun i _ r _ => (abs_sub ..).trans (add_le_add (H.2.2 r).1 (H.2.2 _).1))).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((abs_sub ..).trans
        (add_le_add (hq.2.2.2 t).2 (hq.2.2.2 s).2))) (add_nonneg hD hD)) hD
  refine ⟨fun k => (integrable_const _).mono' (hm k).aestronglyMeasurable (hg k),?_⟩
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => D * ((D+D) * (C+C))) (fun k => (continuous_abs.measurable.comp (hm k)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · simpa only [Real.norm_eq_abs,abs_abs] using hg k
  · filter_upwards [ha] with ω H
    simpa only [abs_zero] using (path_gap M H.1 (fun r => (H.2.2 r).2) H.2.1).abs

#print axioms gap_limit
end DotBias6.LogGrid
