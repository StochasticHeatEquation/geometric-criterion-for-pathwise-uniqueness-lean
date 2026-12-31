import Unified.Theory10.RingExtension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

def BTest {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B

structure BP {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ) (g : α → ℝ) (B : ℝ) : Prop where
  meas : ∀ n, Measurable (f n)
  bound : ∀ n x, ‖f n x‖ ≤ B
  target : Measurable g
  lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

theorem BP.upper {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ} {B : ℝ}
    (h : BP f g B) (x : α) : ‖g x‖ ≤ B :=
  le_of_tendsto (h.lim x).norm (Eventually.of_forall fun n => h.bound n x)

theorem one_bound (s : Set ℝ) (x : ℝ) : ‖oneSet s x‖ ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [oneSet,hx]

theorem one_test {s : Set ℝ} (hs : MeasurableSet s) : BTest (oneSet s) :=
  ⟨measurable_const.indicator hs,1,one_bound s⟩

theorem one_union {s t : Set ℝ} (h : Disjoint s t) :
    oneSet (s ∪ t) = oneSet s + oneSet t := by
  ext x
  by_cases hx : x ∈ s
  · simp [oneSet,hx,disjoint_left.mp h hx]
  by_cases ht : x ∈ t <;> simp [oneSet,hx,ht]

structure ClosedReads (Q : (ℝ → ℝ) → Prop) : Prop where
  basic : ∀ s ∈ ringSets, Q (oneSet s)
  add : ∀ {f g}, BTest f → BTest g → Q f → Q g → Q (f + g)
  mul : ∀ {f}, BTest f → Q f → ∀ c : ℝ, Q (fun x => c * f x)
  limit : ∀ {f g B}, BP f g B → (∀ n, Q (f n)) → Q g

variable {Q : (ℝ → ℝ) → Prop}

theorem ClosedReads.indicators (h : ClosedReads Q) (s : Set ℝ) (hs : MeasurableSet s) :
    Q (oneSet s) := by
  induction s,hs using MeasurableSpace.induction_on_inter ring_gen ring_pi with
  | empty => exact h.basic _ ring_alg.empty_mem
  | basic s hs => exact h.basic _ hs
  | compl s hs ih =>
    have he : oneSet sᶜ = oneSet univ + fun x => -1 * oneSet s x := by
      ext x
      by_cases hx : x ∈ s <;> simp [oneSet,hx]
    rw [he]
    refine h.add (one_test MeasurableSet.univ) ⟨measurable_const.mul (one_test hs).1,1,?_⟩
      (h.basic _ ring_alg.univ_mem) (h.mul (one_test hs) ih _)
    intro x
    simpa using one_bound s x
  | iUnion f hd hm ih =>
    let s (n : ℕ) := ⋃ i ∈ Finset.range n, f i
    have sm (n : ℕ) : MeasurableSet (s n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
    refine h.limit (f := fun n => oneSet (s n)) (B := 1)
      ⟨fun n => (one_test (sm n)).1,fun n => one_bound _,(one_test (.iUnion hm)).1,?_⟩ ?_
    · intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ ⋃ i, f i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_gt_atTop i] with n hn
        have hn' : x ∈ s n := mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hi⟩
        simp [oneSet,hx,hn']
      filter_upwards with n
      have hn : x ∉ s n := fun e => hx ((iUnion₂_subset fun i _ => subset_iUnion f i) e)
      simp [oneSet,hx,hn]
    intro n
    induction n with
    | zero => simpa [s] using h.basic _ ring_alg.empty_mem
    | succ n hn =>
      have he : s (n+1) = f n ∪ s n := by
        unfold s
        rw [Finset.range_add_one]
        change (⋃ i ∈ (↑(insert n (Finset.range n)) : Set ℕ), f i) = _
        rw [Finset.coe_insert,Set.biUnion_insert]
        rfl
      have hd' : Disjoint (f n) (s n) := disjoint_iUnion_right.mpr fun i =>
        disjoint_iUnion_right.mpr fun hi => hd (Finset.mem_range.mp hi).ne'
      rw [he,one_union hd']
      exact h.add (one_test (hm n)) (one_test (sm n)) (ih n) hn

theorem ClosedReads.simple (h : ClosedReads Q) (f : SimpleFunc ℝ ℝ) : Q f := by
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have he : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        fun x => c * oneSet s x := by
      ext x
      by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise,oneSet,hx]
    rw [he]
    exact h.mul (one_test hs) (h.indicators _ hs) c
  | @add f g _ hf hg =>
    exact h.add ⟨f.measurable,f.exists_forall_norm_le⟩ ⟨g.measurable,g.exists_forall_norm_le⟩ hf hg

theorem ClosedReads.all (h : ClosedReads Q) {φ : ℝ → ℝ} (hφ : BTest φ) : Q φ := by
  obtain ⟨hm,B,hB⟩ := hφ
  let s := {x : ℝ | ‖x‖ ≤ B}
  have hz : (0 : ℝ) ∈ s := show ‖(0:ℝ)‖ ≤ B from (norm_zero).le.trans ((norm_nonneg _).trans (hB 0))
  let f := SimpleFunc.approxOn φ hm s 0 hz
  exact h.limit (f := fun n => ⇑(f n)) (B := B)
    ⟨fun n => (f n).measurable,SimpleFunc.approxOn_mem hm hz,hm,
      fun x => SimpleFunc.tendsto_approxOn hm hz (subset_closure (show φ x ∈ s from hB x))⟩
    fun n => h.simple (f n)

end Unified.Theory10
