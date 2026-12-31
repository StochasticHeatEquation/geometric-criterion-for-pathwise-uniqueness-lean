import SHEUnified.K2.MarkedClock
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- On an entire strip one and the same finite tape suffices, even for an
arbitrary supplied predictable field. Only the coefficient is cut off. -/
theorem shot_on_strip {ν : Measure Point} (hb : Boxes k ν) {t : ℝ} {U : ℝ≥0}
    (ht : t ∈ Ioc (0:ℝ) (U:ℝ)) (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) (ω : Ω) (x : ℝ) :
    shot (history k ν U : Measure Point) (marked b γ k v ω) t x =
      shot ν (marked b γ k v ω) t x := by
  have hw (z : Point) (h : ¬ |z.2.1| ≤ (k:ℝ)) : marked b γ k v ω z = 0 := by
    simp [marked,Conditional.coefficient,h]
  have hs : t.toNNReal ≤ U := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have he := shot_sector (t:=t.toNNReal) hb _ hw x
  rw [past_shot,history_past hb hs,← past_shot,Real.coe_toNNReal _ ht.1.le] at he
  exact he

theorem shot_nonneg (ν : Measure Point) (b : Scheme a) (γ : ℝ) (k : ℕ)
    (v : Paths.Field Ω) (ω : Ω) (t x : ℝ) : 0 ≤ shot ν (marked b γ k v ω) t x := by
  refine integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _) ?_
  by_cases hz : z.1 ∈ Ioi (0:ℝ≥0)
  · rw [indicator_of_mem hz]
    exact mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  · rw [indicator_of_notMem hz]

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)

include hk h in
/-- No prior path norms and no identification with the canonical stage.
The nonnegative compensator can be dropped in the upper bound. -/
theorem valid_of_shots (hp : Paths.PredictableField F.predictable v)
    (hs : StageMild P μ k (Driven.observed D L) (Limit.select L (intensity δ)) b γ v) :
    ∀ᵐ ω ∂P, Valid (slices v ω) := by
  filter_upwards [(Limit.boxes D L).1,sparse_history D L,hs] with ω hb hsparse he
  have hm : Measurable (fun z : Plane => slices v ω z.1.toNNReal z.2) :=
    (SHEClosed.Weighted.field_measurable F hp).comp
      (f:=fun z : Plane => (ω,z)) (measurable_const.prodMk measurable_id)
  have hm' : Measurable (value (slices v ω)) := NNReal.continuous_coe.measurable.comp hm
  have hg : Measurable (marked b γ k v ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hp).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  let p := recipe L b hk h.range
  let u : Profile := fun t x => (v t.toNNReal ω x : ℝ)
  have hcoef : strength p u = marked b γ k v ω := by
    funext z
    unfold strength marked
    simp only [u,Real.toNNReal_coe]
    exact congrArg (fun a => a * max z.2.2 0)
      (recipe_coeff L b hk h.range z.2.1 (v z.1 ω z.2.1))
  have hl (U : ℝ≥0) {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
      MemLp (value (slices v ω)) q (Clock.spaceTime U) := by
    let M := history k (Driven.observed D L ω) U
    have hbound := forcing_lp p μ (by positivity : 0 < 1/(k:ℝ)) U (hsparse U) u hq
    change MemLp (fun z : Plane => HeatStart.evolve μ (z.1+1/(k:ℝ)) z.2 +
      shot (M : Measure Point) (strength p u) z.1 z.2) q (Clock.spaceTime U) at hbound
    rw [hcoef] at hbound
    refine hbound.of_le hm'.aestronglyMeasurable ?_
    have hheat : Measurable (fun z : Plane => HeatStart.evolve μ (z.1+1/(k:ℝ)) z.2) :=
      Absorption.joint_heat.comp (f:=fun z : Plane => (μ,z.1+1/(k:ℝ),z.2)) (by fun_prop)
    have hshot := shot_meas (ν:=(M : Measure Point)) hg
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hm'.norm (hheat.add hshot).norm)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he] with t ht he'
    filter_upwards [he'] with x hx
    change ‖(v t.toNNReal ω x : ℝ)‖ ≤ ‖HeatStart.evolve μ (t+1/(k:ℝ)) x +
      shot (M : Measure Point) (marked b γ k v ω) t x‖
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _),hx]
    dsimp only [M,Driven.observed]
    rw [shot_on_strip hb ht b γ v ω x]
    exact (sub_le_self _ (shot_nonneg _ _ _ _ _ _ _ _)).trans (le_abs_self _)
  exact ⟨hm,fun n => hl n (Or.inl rfl),fun n => hl n (Or.inr rfl)⟩

include h in
theorem finite_of_shots (hp : Paths.PredictableField F.predictable v)
    (hs : StageMild P μ k (Driven.observed D L) (Limit.select L (intensity δ)) b γ v) :
    FiniteOn P (Driven.observed D L) (Limit.select L (intensity δ)) μ b hk γ v T := by
  intro w
  have hv := valid_of_shots D L μ b hk h hp hs
  exact (mild_of_stage D L μ b hk h hp hv hs w).trans
    (EventuallyEq.of_eq (pre_eq D L b γ (test_good w) (test_within w) hp).symm)

end SHEUnified.K2

#check SHEUnified.K2.shot_on_strip
#print axioms SHEUnified.K2.shot_on_strip
#check SHEUnified.K2.shot_nonneg
#print axioms SHEUnified.K2.shot_nonneg
#check SHEUnified.K2.valid_of_shots
#print axioms SHEUnified.K2.valid_of_shots
#check SHEUnified.K2.finite_of_shots
#print axioms SHEUnified.K2.finite_of_shots
