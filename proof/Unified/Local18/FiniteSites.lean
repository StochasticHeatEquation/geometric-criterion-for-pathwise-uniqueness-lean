import Unified.Local18.FinitePair
import Mathlib.Topology.MetricSpace.Thickening

/-! A single deterministic family for both the compact interval test in
v8 zoom-boundary-hits-proof and the off-diagonal input in AtomicKernel. -/
open MeasureTheory Set Unified.Shift
open scoped ENat
noncomputable section
namespace Unified.Local18

variable {m : ℕ} {x a b : Fin m → ℝ} {ρ : ℝ}

/-- All fields refer to the same sites and open gaps. -/
structure PairSites (x a b : Fin m → ℝ) (ρ : ℝ) : Prop where
  radius : 0 < ρ
  distinct : Function.Injective x
  endpoints : ∀ i, a i < b i
  separated : Pairwise fun i j =>
    Disjoint (closedConvexHull ℝ (insert (x i) (Ioo (a i) (b i))))
      (closedConvexHull ℝ (insert (x j) (Ioo (a j) (b j))))
  window : ∀ i, closedConvexHull ℝ (insert (x i) (Ioo (a i) (b i))) ⊆ Ioo (-1:ℝ) 1
  distance : ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ j, ρ ≤ |x j - y|
  enlarged : ∀ i, ∀ r : ℝ, r < ρ/2 →
    ∀ y ∈ Icc (a i - r) (b i + r), ∀ j, ρ/2 ≤ |x j - y|

theorem PairSites.intervals (h : PairSites x a b ρ) (i : Fin m) :
    IsOpen (Ioo (a i) (b i)) ∧ (Ioo (a i) (b i)).Nonempty ∧
    Bornology.IsBounded (Ioo (a i) (b i)) ∧ closure (Ioo (a i) (b i)) = Icc (a i) (b i) :=
  ⟨isOpen_Ioo,nonempty_Ioo.mpr (h.endpoints i),Metric.isBounded_Ioo _ _,
    closure_Ioo (h.endpoints i).ne⟩

/-- The final premise of Theory03.Forward.gap_pair_bound for any enlarged
cover member, with one positive distance valid for all labels. -/
theorem PairSites.gap_input (h : PairSites x a b ρ) (i : Fin m) {r : ℝ} (hr : r < ρ/2)
    {A : Set ℝ} (ha : A ⊆ Metric.cthickening r (closure (Ioo (a i) (b i)))) :
    ∀ y ∈ A, ∀ j, ρ/2 ≤ |x j - y| := by
  rw [(h.intervals i).2.2.2] at ha
  intro y hy j
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' (half_pos h.radius) hr _ (ha hy))
  have ht := dist_triangle (x j) y z
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq] at ht
  rw [Real.dist_eq] at hd
  linarith [h.distance i z hz j]

/-- The deterministic implication of FinitePair instantiated on these intervals. -/
theorem PairSites.boundary (h : PairSites x a b ρ) {η : FiniteMeasure ℝ}
    (reg : η ∈ regularMeasures) (pos : ∀ i, 0 < readProfile η (x i))
    (gap : ∀ i, (η : Measure ℝ) (Ioo (a i) (b i)) = 0) :
    (m : ℕ∞) ≤ (frontier {y | readProfile η y = 0} ∩ Ioo (-1:ℝ) 1).encard :=
  finite_pair_boundary (x:=x) (J:=fun i => Ioo (a i) (b i)) reg
    (fun i => (h.intervals i).1) (fun i => (h.intervals i).2.1)
    h.separated h.window pos gap

/-- Use four units per pair, reserving one unit at the right edge.
The denominator is positive even for the empty family. -/
theorem finite_pair_sites (m : ℕ) :
    ∃ (x a b : Fin m → ℝ) (ρ : ℝ), PairSites x a b ρ := by
  let ρ := (4 * (m:ℝ) + 1)⁻¹
  have hp : 0 < ρ := by unfold ρ; positivity
  have unit : (4 * (m:ℝ) + 1) * ρ = 1 := mul_inv_cancel₀ (by positivity)
  let x := fun i : Fin m => 4 * (i.val:ℝ) * ρ
  let a := fun i => x i + ρ
  let b := fun i => x i + 2*ρ
  have step (i j : Fin m) (h : i < j) : x i + 4*ρ ≤ x j := by
    have hij : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    unfold x
    linarith [mul_le_mul_of_nonneg_right hij hp.le]
  have inc : StrictMono x := fun i j h => by linarith [step i j h]
  have bound (i : Fin m) : b i < 1 := by
    have hi : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast (show i.val + 1 ≤ m from i.isLt)
    unfold b x
    linarith [mul_le_mul_of_nonneg_right hi hp.le]
  have hull (i : Fin m) :
      closedConvexHull ℝ (insert (x i) (Ioo (a i) (b i))) ⊆ Icc (x i) (b i) := by
    refine closedConvexHull_min ?_ (convex_Icc _ _) isClosed_Icc
    rintro y (rfl | hy)
    · exact ⟨le_rfl,by unfold b; linarith⟩
    exact ⟨le_trans (show x i ≤ a i by unfold a; linarith) hy.1.le,hy.2.le⟩
  have apart (i j : Fin m) (h : i < j) : b i < x j := by
    unfold b
    linarith [step i j h]
  have away (i j : Fin m) : x j + ρ ≤ a i ∨ b i + ρ ≤ x j := by
    rcases le_or_gt j i with hj|hj
    · left
      unfold a
      linarith [inc.monotone hj]
    · right
      unfold b
      linarith [step i j hj]
  refine ⟨x,a,b,ρ,hp,inc.injective,fun i => ?_,?_,?_,?_,?_⟩
  · unfold a b
    linarith
  · intro i j hij
    refine disjoint_left.mpr fun y hi hj => ?_
    obtain ⟨li,ui⟩ := hull i hi
    obtain ⟨lj,uj⟩ := hull j hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (apart i j h).not_ge (lj.trans ui)
    exact (apart j i h).not_ge (li.trans uj)
  · intro i y hy
    have hz : 0 ≤ x i := by unfold x; positivity
    exact ⟨lt_of_lt_of_le (by linarith : -1 < x i) (hull i hy).1,
      lt_of_le_of_lt (hull i hy).2 (bound i)⟩
  · rintro i y ⟨hl,hu⟩ j
    rcases away i j with h|h
    · linarith [neg_le_abs (x j - y)]
    linarith [le_abs_self (x j - y)]
  · rintro i r hr y ⟨hl,hu⟩ j
    rcases away i j with h|h
    · linarith [neg_le_abs (x j - y)]
    linarith [le_abs_self (x j - y)]

example : ∃ (x a b : Fin 0 → ℝ) (ρ : ℝ), PairSites x a b ρ := finite_pair_sites 0

end Unified.Local18

#check Unified.Local18.PairSites
#print axioms Unified.Local18.PairSites
#check Unified.Local18.PairSites.intervals
#print axioms Unified.Local18.PairSites.intervals
#check Unified.Local18.PairSites.gap_input
#print axioms Unified.Local18.PairSites.gap_input
#check Unified.Local18.PairSites.boundary
#print axioms Unified.Local18.PairSites.boundary
#check Unified.Local18.finite_pair_sites
#print axioms Unified.Local18.finite_pair_sites
#check Unified.Local18.finite_pair_boundary
#print axioms Unified.Local18.finite_pair_boundary
#check Metric.cthickening_subset_thickening'
#print axioms Metric.cthickening_subset_thickening'
#check Metric.mem_thickening_iff
#print axioms Metric.mem_thickening_iff
#check closedConvexHull_min
#print axioms closedConvexHull_min
