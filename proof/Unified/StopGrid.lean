import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic

open Set Filter MeasureTheory Topology
open scoped NNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {G : Set Ω}


/-- Round up on a deterministic grid. Each fiber intersected with the event
is known at the corresponding grid time. -/
theorem grid_exists_of_event
    (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) :
    ∃ d : ℕ → Ω → ℝ≥0, (∀ n, (Set.range (d n)).Countable) ∧
      (∀ n ω, τ ω ≤ d n ω) ∧
      (∀ ω, Tendsto (fun n => d n ω) atTop (𝓝 (τ ω))) ∧
      (∀ n t, MeasurableSet[F t] (G ∩ {ω | d n ω = t})) := by
  let r (n k : ℕ) := (k:ℝ≥0) / (n+1)
  let d (n : ℕ) (ω : Ω) := r n ⌈τ ω * (n+1)⌉₊
  have hp (n : ℕ) : (0:ℝ≥0) < n+1 := by positivity
  have hlo (n : ℕ) (ω) : τ ω ≤ d n ω := (le_div_iff₀ (hp n)).mpr (Nat.le_ceil _)
  have hmin (n : ℕ) (ω) (k : ℕ) (h : τ ω ≤ r n k) : d n ω ≤ r n k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_le.mpr ((le_div_iff₀ (hp n)).mp h)))
      (hp n).le
  refine ⟨d,fun n => (countable_range (r n)).mono ?_,hlo,fun ω => ?_,fun n t => ?_⟩
  · rintro _ ⟨ω,rfl⟩
    exact ⟨_,rfl⟩
  · have ht : Tendsto (fun n : ℕ => τ ω + 1 / (n+1)) atTop (𝓝 (τ ω)) := by
      simpa using (tendsto_const_nhds (x := τ ω)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => hlo n ω) (fun n => ?_)
    rw [← mul_div_cancel_right₀ (τ ω) (hp n).ne' ,← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (hp n).le
  · by_cases h : t ∈ range (r n)
    · have he : G ∩ {ω | d n ω = t} = (G ∩ {ω | τ ω ≤ t}) \
          ⋃ k : ℕ, ⋃ (_ : r n k < t), G ∩ {ω | τ ω ≤ r n k} := by
        ext ω
        simp only [mem_inter_iff,mem_ofPred_eq,Set.mem_sdiff,mem_iUnion]
        constructor
        · rintro ⟨hg,hd⟩
          refine ⟨⟨hg,(hlo n ω).trans_eq hd⟩,?_⟩
          rintro ⟨k,hk,_,hk'⟩
          exact hk.not_ge (hd ▸ hmin n ω k hk')
        · rintro ⟨⟨hg,ht⟩,hn⟩
          obtain ⟨k,rfl⟩ := h
          exact ⟨hg,le_antisymm (hmin n ω k ht)
            (le_of_not_gt fun hlt => hn ⟨_,hlt,hg,hlo n ω⟩)⟩
      rw [he]
      exact (hG t).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
        F.mono hk.le _ (hG (r n k)))
    · rw [show {ω | d n ω = t} = ∅ from eq_empty_of_forall_notMem fun ω he => h ⟨_,he⟩,
        inter_empty]
      exact @MeasurableSet.empty Ω (F t)

theorem grid_exists (_hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) :
    ∃ d : ℕ → Ω → ℝ≥0, (∀ n, (Set.range (d n)).Countable) ∧
      (∀ n ω, τ ω ≤ d n ω) ∧
      (∀ ω, Tendsto (fun n => d n ω) atTop (𝓝 (τ ω))) ∧
      (∀ n t, MeasurableSet[F t] (G ∩ {ω | d n ω = t})) :=
  grid_exists_of_event hG

end Unified.Tail
