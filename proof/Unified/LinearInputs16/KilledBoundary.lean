import Unified.LinearInputs16.KilledMesh
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

theorem exit_unique (V : Window) (T : ℝ≥0) (n : ℕ) (x : ℝ) (w : Traj) {i j : ℕ}
    (hi : w ∈ V.live ((gridTime T n i:ℝ≥0),x) \ V.live ((gridTime T n (i+1):ℝ≥0),x))
    (hj : w ∈ V.live ((gridTime T n j:ℝ≥0),x) \ V.live ((gridTime T n (j+1):ℝ≥0),x)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.2 (live_mono V (grid_mono T n h) x hj.1))
  · exact h
  · exact False.elim (hj.2 (live_mono V (grid_mono T n h) x hi.1))

theorem exitSum_cases (V : Window) (T : ℝ≥0) (n : ℕ) (x k : ℝ) (w : Traj) :
    exitSum V T n x k w = 0 ∨
      ∃ j < n, w ∈ V.live ((gridTime T n j:ℝ≥0),x) \ V.live ((gridTime T n (j+1):ℝ≥0),x) ∧
        exitSum V T n x k w = sineWeight k x (gridTime T n (j+1)) w := by
  classical
  by_cases h : ∃ j < n, w ∈ V.live ((gridTime T n j:ℝ≥0),x) \ V.live ((gridTime T n (j+1):ℝ≥0),x)
  · obtain ⟨j,hj,hE⟩ := h
    refine Or.inr ⟨j,hj,hE,?_⟩
    rw [exitSum,Finset.sum_eq_single j]
    · exact indicator_of_mem hE _
    · intro i hi hij
      apply indicator_of_notMem
      exact fun h => hij (exit_unique V T n x w h hE)
    · exact fun h => False.elim (h (Finset.mem_range.mpr hj))
  · left
    apply Finset.sum_eq_zero
    intro j hj
    apply indicator_of_notMem
    exact fun he => h ⟨j,Finset.mem_range.mp hj,he⟩

theorem exitSum_bound (V : Window) (T : ℝ≥0) (n : ℕ) (x k : ℝ) (w : Traj) :
    ‖exitSum V T n x k w‖ ≤ Real.exp ((T:ℝ)*k^2/2) := by
  rcases exitSum_cases V T n x k w with h|⟨j,hj,he,hh⟩
  · rw [h,norm_zero]; positivity
  · rw [hh]
    apply sineWeight_bound
    have hn : n ≠ 0 := by omega
    exact (grid_mono T n hj).trans_eq (grid_end T hn)

theorem boundary_in_exit {a b x : ℝ} {s t : ℝ≥0} {w : Traj}
    (hs : w ∈ (interval a b).live ((s:ℝ),x))
    (ht : w ∉ (interval a b).live ((t:ℝ),x)) :
    ∃ r ∈ Icc s t, x+w r = a ∨ x+w r = b := by
  rw [Window.live_iff] at hs ht
  simp only [Real.toNNReal_coe] at hs ht
  push_neg at ht
  obtain ⟨u,hu,hbad⟩ := ht
  have hsu : s < u := lt_of_not_ge (fun h => hbad (hs u h))
  have hgood : x+w s ∈ Ioo a b := hs s le_rfl
  have hbad' : x+w u ∉ Ioo a b := hbad
  have hcont : ContinuousOn (fun r : ℝ≥0 => x+w r) (Icc s u) :=
    (continuous_const.add w.continuous).continuousOn
  rcases not_and_or.mp hbad' with ha|hb
  · obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hsu.le hcont
      ⟨le_of_not_gt ha,hgood.1.le⟩
    exact ⟨r,⟨hr.1,hr.2.trans hu⟩,Or.inl he⟩
  · obtain ⟨r,hr,he⟩ := intermediate_value_Icc hsu.le hcont
      ⟨hgood.2.le,le_of_not_gt hb⟩
    exact ⟨r,⟨hr.1,hr.2.trans hu⟩,Or.inr he⟩

theorem exitSum_tendsto {a b x k : ℝ} (T : ℝ≥0)
    (ha : Real.sin (k*a) = 0) (hb : Real.sin (k*b) = 0) (w : Traj) :
    Tendsto (fun n : ℕ => exitSum (interval a b) T n x k w) atTop (𝓝 0) := by
  let g : ℝ≥0 → ℝ := fun s => sineWeight k x s w
  have hg : Continuous g := by unfold g sineWeight; fun_prop
  have hu := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ≥0) T) hg.continuousOn)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := hu ε hε
  have hgrid : Tendsto (fun n : ℕ => (T:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hgrid δ hδ
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hsmall := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hsmall
  rcases exitSum_cases (interval a b) T n x k w with h|⟨j,hj,he,hh⟩
  · rw [h,dist_self]; exact hε
  · obtain ⟨r,hr,hbnd⟩ := boundary_in_exit he.1 he.2
    rw [hh]
    have hjT : gridTime T n (j+1) ≤ T := (grid_mono T n hj).trans_eq (grid_end T hn0)
    have hrT : r ≤ T := hr.2.trans hjT
    have hz : g r = 0 := by
      unfold g sineWeight
      rcases hbnd with h|h
      · rw [h,ha,mul_zero]
      · rw [h,hb,mul_zero]
    have hd : dist (gridTime T n (j+1)) r < δ := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))]
      have hR := NNReal.coe_le_coe.mpr hr.1
      have heq : (gridTime T n (j+1):ℝ≥0) = gridTime T n j + T/(n:ℝ≥0) := grid_add T n j
      have hEq := congrArg NNReal.toReal heq
      push_cast at hEq
      linarith
    have hfin := hU (gridTime T n (j+1)) ⟨bot_le,hjT⟩ r ⟨bot_le,hrT⟩ hd
    rw [hz] at hfin
    exact hfin

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.exitSum_tendsto
