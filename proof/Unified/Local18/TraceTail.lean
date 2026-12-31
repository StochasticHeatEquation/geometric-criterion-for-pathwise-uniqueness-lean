import Unified.Local18.TailGrid
import Unified.Paths

/-! Trace declarations and the version proof from group 17, 6b7e24905,
PinActualEndpointLimit, BackwardActual and BackwardTrace. Their names
are isolated here, as the other working tree is not on this Lake path.
In version the unit time coercion is simplified before rewriting. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
namespace Unified.Local18.Backward.Pinned

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ}

theorem approach {T : ℝ≥0} (ht : 0 < T) :
    ∃ s : ℕ → ℝ≥0, (∀ n, s n < T) ∧ Tendsto s atTop (𝓝[<] T) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[<] T)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hs.eventually self_mem_nhdsWithin)
  exact ⟨fun k => s (k+n),fun k => hn _ (Nat.le_add_left _ _),hs.comp (tendsto_add_atTop_nat n)⟩

def back (X : Paths.Process Ω) (T : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :=
  HeatStart.evolve (X s ω) (T-s : ℝ) x

def endpoint (μ : FiniteMeasure ℝ) (T : ℝ≥0) (x : ℝ) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  HeatStart.evolve μ T x + M T ω

structure Trace (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (T : ℝ≥0) (x : ℝ) (M : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted F M
  cadlag : ∀ ω, IsCadlag (fun s => M s ω)
  zero : ∀ᵐ ω ∂P, M 0 ω = 0
  peak : (∫⁻ ω, Tail.maximum 0 T M ω ∂P) ≠ ∞
  left : ∀ᵐ ω ∂P, Tendsto (fun s => M s ω) (𝓝[<] T) (𝓝 (M T ω))
  heat : ∀ s < T, back X T x s =ᵐ[P] fun ω => HeatStart.evolve μ T x + M s ω

theorem Trace.positive (h : Trace P F μ X T x M) (ht : 0 < T) :
    ∀ᵐ ω ∂P, 0 ≤ endpoint μ T x M ω := by
  obtain ⟨s,hs,hl⟩ := approach ht
  filter_upwards [h.left,ae_all_iff.mpr (fun n => h.heat _ (hs n))] with ω hw he
  apply ge_of_tendsto ((hw.comp hl).const_add (HeatStart.evolve μ T x))
  filter_upwards with n
  rw [Function.comp_apply,← he n]
  exact HeatStart.nonneg _ _ _

def projection (μ : FiniteMeasure ℝ) (x : ℝ) (M : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (w : Ω) :=
  HeatStart.evolve μ 1 x + M s w

theorem version (tr : Trace P F μ X 1 x M) :
    (∀ s < 1, back X 1 x s =ᵐ[P] projection μ x M s) ∧
    (∀ w, IsCadlag (fun s => projection μ x M s w)) ∧
    ∀ᵐ w ∂P, Tendsto (fun s => projection μ x M s w) (𝓝[<] 1) (𝓝 (projection μ x M 1 w)) ∧
      ∀ s ≤ 1, 0 ≤ projection μ x M s w := by
  have hc (w : Ω) : IsCadlag (fun s => projection μ x M s w) :=
    IsCadlag.const.add (tr.cadlag w)
  refine ⟨tr.heat,hc,?_⟩
  have h (n : ℕ) : ∀ᵐ w ∂P, denseSeq ℝ≥0 n < 1 → 0 ≤ projection μ x M (denseSeq ℝ≥0 n) w := by
    by_cases hn : denseSeq ℝ≥0 n < 1
    · filter_upwards [tr.heat _ hn] with w hw _
      unfold projection
      simp only [NNReal.coe_one] at hw
      rw [← hw]
      exact HeatStart.nonneg _ _ _
    exact Eventually.of_forall fun _ e => (hn e).elim
  filter_upwards [tr.left,tr.positive zero_lt_one,ae_all_iff.mpr h] with w hl hp hw
  refine ⟨hl.const_add (HeatStart.evolve μ 1 x),?_⟩
  intro s hs
  rcases hs.eq_or_lt with rfl | lt
  · exact hp
  by_contra! hn
  have bad : ∀ᶠ t in 𝓝[>] s, projection μ x M t w < 0 :=
    ((hc w).isRightContinuous s).eventually (gt_mem_nhds hn)
  obtain ⟨t,ht,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bad
  obtain ⟨_,⟨n,rfl⟩,h1,h2⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min ht lt)
  exact (hw n (lt_min_iff.mp h2).2).not_gt (he ⟨h1,(lt_min_iff.mp h2).1⟩)

end Unified.Local18.Backward.Pinned

namespace Unified.Local18.Backward
open Pinned
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [F.IsComplete P]
  {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {x α γ : ℝ} {B : ℝ → ℝ≥0∞}

/-- Input form of Local17.Backward.close, with B q standing for growthC.
The same extension works for all stopping times. Conditional bounds
hold almost surely for each stopping time separately. -/
theorem trace_descent (ha : 1 < α) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (hf : ∀ q : ℝ, 1 < q → q < α → B q ≠ ∞)
    (bound : ∃ M, Trace P F μ X 1 x M ∧ ∀ r < 1, ∀ q : ℝ, 1 ≤ q → q < α →
      P⁻[fun w => Tail.maximum r 1 (projection μ x M) w ^ q | F r] ≤ᵐ[P] fun w =>
        B q * (1 + ENNReal.ofReal (back X 1 x r w) ^ (q*γ))) :
    ∃ M, Trace P F μ X 1 x M ∧
      (∀ᵐ w ∂P, Tendsto (fun s => projection μ x M s w) (𝓝[<] 1)
        (𝓝 (projection μ x M 1 w)) ∧ ∀ s ≤ 1, 0 ≤ projection μ x M s w) ∧
      ∃ q : ℝ, 1 < q ∧ q < α ∧ ∀ τ : Ω → ℝ≥0,
        ∀ ht : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)), (∀ w, τ w ≤ 1) →
        P[osc (projection μ x M) τ | ht.measurableSpace] ≤ᵐ[P]
          cost (projection μ x M) γ ((B q).toReal^(1/q)) τ := by
  obtain ⟨M,tr,hb⟩ := bound
  have hv := (version tr).2.2
  exact ⟨M,tr,hv,bridge_descent (μ := μ) (Y := X) (x := x) ha hg hg' hf tr.adapted tr.cadlag
    tr.zero tr.heat (hv.mono fun _ hw => hw.2) hb⟩

end Unified.Local18.Backward

#check Unified.Local18.Backward.Pinned.approach
#print axioms Unified.Local18.Backward.Pinned.approach
#check Unified.Local18.Backward.Pinned.back
#print axioms Unified.Local18.Backward.Pinned.back
#check Unified.Local18.Backward.Pinned.endpoint
#print axioms Unified.Local18.Backward.Pinned.endpoint
#check Unified.Local18.Backward.Pinned.Trace
#print axioms Unified.Local18.Backward.Pinned.Trace
#check Unified.Local18.Backward.Pinned.Trace.positive
#print axioms Unified.Local18.Backward.Pinned.Trace.positive
#check Unified.Local18.Backward.Pinned.projection
#print axioms Unified.Local18.Backward.Pinned.projection
#check Unified.Local18.Backward.Pinned.version
#print axioms Unified.Local18.Backward.Pinned.version
#check Unified.Local18.Backward.trace_descent
#print axioms Unified.Local18.Backward.trace_descent
