import Unified.Theory05.GridCell

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {C : ℝ}

def totals (f : RealTest) (a x : ℝ≥0 → ℝ) (M : Mesh s t) (k : ℕ) :=
  M.total (fun l r => remainder f (a l) (x l) (a r) (x r)) k

def weight (a x : ℝ≥0 → ℝ) (M : Mesh s t) (k : ℕ) :=
  M.total (fun l r => (x r - x l)^2 + (a r-a l)) k

theorem uniform (f : RealTest) (C : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a x : ℝ≥0 → ℝ}, Monotone a → (∀ u, (a u,x u) ∈ box C) →
      ∀ (M : Mesh s t) (k : ℕ), |totals f a x M k| ≤ D * weight a x M k := by
  obtain ⟨A,ha,ha'⟩ := osc_bound f.ca C
  obtain ⟨B,hb,hb'⟩ := osc_bound f.cxx C
  refine ⟨max A B,ha.trans (le_max_left ..),?_⟩
  intro a x hm h M k
  unfold totals weight Mesh.total
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  refine rem_bound f (h _) (h _) (hm (M.mono k (Nat.le_succ i)))
    (ha.trans (le_max_left ..)) ?_ ?_
  · exact fun z hz _ _ => (ha' _ hz _ (h _)).trans (le_max_left ..)
  · exact fun z hz _ _ => (hb' _ hz _ (h _)).trans (le_max_right ..)

theorem fine (f : RealTest) {a x : ℝ≥0 → ℝ} (hm : Monotone a)
    (ha : Continuous a) (hx : Continuous x) (h : ∀ u, (a u,x u) ∈ box C)
    (M : Mesh s t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, |totals f a x M k| ≤ ε * weight a x M k := by
  obtain ⟨δ,hδ,h1⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact C).uniformContinuousOn_of_continuous f.ca.continuousOn) ε he
  obtain ⟨η,hη,h2⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact C).uniformContinuousOn_of_continuous f.cxx.continuousOn) ε he
  have hp := lt_min hδ hη
  filter_upwards [M.small ha hp,M.small hx hp] with k hk hk'
  unfold totals weight Mesh.total
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  have hii := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hd (z : ℝ × ℝ) (hu : |z.1 - a (M.p k i)| ≤ |a (M.p k (i+1)) - a (M.p k i)|)
      (hv : |z.2 - x (M.p k i)| ≤ |x (M.p k (i+1)) - x (M.p k i)|) :
      dist z (a (M.p k i),x (M.p k i)) < min δ η := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (hu.trans_lt (hk i hii)) (hv.trans_lt (hk' i hii))
  refine rem_bound f (h _) (h _) (hm (M.mono k (Nat.le_succ i))) he.le ?_ ?_
  · intro z hz hu hv
    apply le_of_lt
    simpa only [Real.dist_eq,Function.uncurry] using! h1 z hz _ (h (M.p k i)) ((hd z hu hv).trans_le (min_le_left ..))
  · intro z hz hu hv
    apply le_of_lt
    simpa only [Real.dist_eq,Function.uncurry] using! h2 z hz _ (h (M.p k i)) ((hd z hu hv).trans_le (min_le_right ..))

#print axioms fine
end Theory05.Walsh.Grid
