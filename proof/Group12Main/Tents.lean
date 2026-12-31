import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group12.Slice

open scoped BigOperators
variable {X E I : Type*} [MetricSpace X] [CompactSpace X]

lemma tent_partition {r : ℝ} (pr : 0 < r) (X : Type*) [MetricSpace X] [CompactSpace X] :
    ∃ (t : Finset X) (w : X → X → ℝ),
      (∀ i, Continuous (w i)) ∧ (∀ i x, 0 ≤ w i x) ∧
      (∀ x, ∑ i ∈ t, w i x = 1) ∧ (∀ i x, w i x ≠ 0 → dist x i < r) := by
  classical
  obtain ⟨t,ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => Metric.ball x r) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self pr⟩)
  let f (i x : X) := max (r - dist x i) 0
  have nn (i x) : 0 ≤ f i x := le_max_right .. 
  have c (i) : Continuous (f i) := by unfold f; fun_prop
  let D (x : X) := ∑ i ∈ t, f i x
  have cd : Continuous D := continuous_finsetSum _ (fun i _ => c i)
  have pd (x) : 0 < D x := by
    obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact Finset.sum_pos' (fun j _ => nn j x) ⟨i,hi,
      (sub_pos.mpr (Metric.mem_ball.mp k)).trans_le (le_max_left ..)⟩
  refine ⟨t,fun i x => f i x / D x,fun i => (c i).div cd (fun x => (pd x).ne'),
    fun i x => div_nonneg (nn i x) (pd x).le,fun x => ?_,fun i x h => ?_⟩
  · rw [← Finset.sum_div]
    exact div_self (pd x).ne'
  by_contra! hx
  exact h (by simp [f,max_eq_right (sub_nonpos.mpr hx)])

theorem finite_interpolate (z : E → X) (G : Set E) (F : E → I → ℝ)
    {C ε δ : ℝ} (hc : 0 ≤ C) (_he : 0 < ε) (hd : 0 < δ)
    (size : ∀ x ∈ G, ∀ i, |F x i| ≤ C)
    (close : ∀ x ∈ G, ∀ y ∈ G, dist (z x) (z y) < δ → ∀ i, |F x i - F y i| ≤ ε) :
    ∃ (t : Finset X) (w : X → X → ℝ) (a : X → I → ℝ),
      (∀ i, Continuous (w i)) ∧ (∀ j i, |a j i| ≤ C) ∧
      (∀ x i, |∑ j ∈ t, a j i * w j x| ≤ C) ∧
      (∀ x ∈ G, ∀ i, |F x i - ∑ j ∈ t, a j i * w j (z x)| ≤ ε) := by
  classical
  obtain ⟨t,w,c,p,one,supp⟩ := tent_partition (half_pos hd) X
  have a' (j : X) : ∃ a : I → ℝ, (∀ i, |a i| ≤ C) ∧
      ∀ x ∈ G, w j (z x) ≠ 0 → ∀ i, |F x i - a i| ≤ ε := by
    by_cases h : ∃ y ∈ G, w j (z y) ≠ 0
    · obtain ⟨y,hy,ey⟩ := h
      refine ⟨F y,size y hy,fun x hx ex => close x hx y hy ?_⟩
      rw [← add_halves δ]
      exact (dist_triangle _ j _).trans_lt
        (add_lt_add (supp j _ ex) (by rw [dist_comm]; exact supp j _ ey))
    exact ⟨fun _ => 0,fun _ => by simpa using hc,fun x hx ex => False.elim (h ⟨x,hx,ex⟩)⟩
  choose a ha near using a'
  refine ⟨t,w,a,c,ha,fun x i => ?_,fun x hx i => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun j => C * w j x) ?_).trans_eq ?_)
    · intro j hj
      rw [abs_mul,abs_of_nonneg (p j x)]
      exact mul_le_mul_of_nonneg_right (ha j i) (p j x)
    rw [← Finset.mul_sum,one,mul_one]
  have eq : F x i = ∑ j ∈ t, F x i * w j (z x) := by rw [← Finset.mul_sum,one,mul_one]
  rw [eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun j => ε * w j (z x)) ?_).trans_eq ?_)
  · intro j hj
    rw [← sub_mul,abs_mul,abs_of_nonneg (p j _)]
    by_cases h : w j (z x) = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (near j x hx h i) (p j _)
  rw [← Finset.mul_sum,one,mul_one]


theorem tent_means {E : Type*} [MeasurableSpace E]
    {Q : ℕ → Measure E} {P : Measure E} [∀ n, IsProbabilityMeasure (Q n)]
    [IsProbabilityMeasure P] {z : E → X} [MeasurableSpace X] [BorelSpace X]
    (mz : Measurable z) (t : Finset X) (w : X → X → ℝ) (cw : ∀ j, Continuous (w j))
    (a : X → I → ℝ) {C ε : ℝ} (he : 0 < ε) (ha : ∀ j i, |a j i| ≤ C)
    (conv : ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ x, f (z x) ∂Q n)
      atTop (𝓝 (∫ x, f (z x) ∂P))) :
    ∀ᶠ n in atTop, ∀ i,
      |(∫ x, ∑ j ∈ t, a j i * w j (z x) ∂Q n) - (∫ x, ∑ j ∈ t, a j i * w j (z x) ∂P)| ≤ ε := by
  let H := fun (p : Measure E) j => ∫ x, w j (z x) ∂p
  have hs : Tendsto (fun n => ∑ j ∈ t, C * |H (Q n) j - H P j|) atTop (𝓝 0) := by
    simpa only [H,sub_self,abs_zero,mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum t (fun j _ => (((conv _ (cw j)).sub_const (H P j)).abs.const_mul C))
  have eq (p : Measure E) [IsProbabilityMeasure p] (i) :
      (∫ x, ∑ j ∈ t, a j i * w j (z x) ∂p) = ∑ j ∈ t, a j i * H p j := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul,H]
    intro j _
    obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn (cw j).continuousOn
    exact (Integrable.of_bound ((cw j).measurable.comp mz).aestronglyMeasurable B
      (ae_of_all p fun x => b (z x) (mem_univ _))).const_mul (a j i)
  filter_upwards [hs.eventually (ge_mem_nhds he)] with n hn
  intro i
  rw [eq,eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hn)
  intro j hj
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha j i) (abs_nonneg _)


end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.tent_partition
#print axioms SHEUnified.Group12.Slice.tent_partition
#check SHEUnified.Group12.Slice.finite_interpolate
#print axioms SHEUnified.Group12.Slice.finite_interpolate
#check SHEUnified.Group12.Slice.tent_means
#print axioms SHEUnified.Group12.Slice.tent_means
