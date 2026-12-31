import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.Process.HittingTime

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace Dot03Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]

def down (V : ℝ≥0 → Ω → ℝ) (b : ℝ) (ω : Ω) : ℝ≥0 :=
  Function.hittingBtwn (fun t => V t ω) (Iio b) 0 1

theorem exact_downward_passage {V : ℝ≥0 → Ω → ℝ} (b : ℝ) (ha : Adapted F V)
    (hr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < 1 →
      ContinuousWithinAt (fun s => V s ω) (Ici t) t)
    (hi : ∀ᵐ ω ∂P, b ≤ V 0 ω)
    (hj : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < 1 →
      ∃ a : ℝ, Tendsto (fun s => V s ω) (𝓝[<] t) (𝓝 a) ∧ a ≤ V t ω) :
    IsStoppingTime F (fun ω => (down V b ω : WithTop ℝ≥0)) ∧
    ∀ᵐ ω ∂P, down V b ω < 1 → V (down V b ω) ω = b := by
  have hit (ω : Ω) (i : ℝ≥0) (h : i ≤ 1) :
      down V b ω < i ↔ ∃ s ∈ Ico (0 : ℝ≥0) i, V s ω < b :=
    Function.hittingBtwn_lt_iff (f := fun s => V s ω) (A := Iio b) (t₀ := 0) h
  constructor
  · apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
    intro i
    simp only [WithTop.coe_lt_coe]
    by_cases h : i ≤ 1
    · let q := denseSeq ℝ≥0
      have hm : MeasurableSet[F i] (⋃ n : ℕ, ⋃ (_ : q n < i), {ω | V (q n) ω < b}) :=
        MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun (hn : q n < i) =>
          F.mono (le_of_lt hn) _ ((ha (q n)) (show MeasurableSet (Iio b) from isOpen_Iio.measurableSet))
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
      apply eventuallyEqSet_iff.2
      filter_upwards [hr] with ω hw
      simp only [mem_setOf_eq, hit ω i h, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨s, hs, hv⟩
        obtain ⟨u, hu, hu'⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hs.2).mp
          ((hw s (hs.2.trans_le h)).preimage_mem_nhdsWithin (Iio_mem_nhds hv))
        obtain ⟨x, hx, ⟨n, rfl⟩⟩ :=
          (show Dense (Set.range q) from denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo s u) isOpen_Ioo
            (Set.nonempty_Ioo.mpr hu.1)
        exact ⟨n, hx.2.trans_le hu.2, hu' ⟨hx.1.le, hx.2⟩⟩
      · rintro ⟨n, hn, hv⟩
        exact ⟨q n, ⟨bot_le, hn⟩, hv⟩
    · have he : ∀ ω, down V b ω < i := fun ω =>
        lt_of_le_of_lt (Function.hittingBtwn_le (fun t => V t ω) (Iio b) 0 1) (lt_of_not_ge h)
      simp [he]
  · filter_upwards [hr, hi, hj] with ω hw h0 hleft
    intro ht
    let t := down V b ω
    apply le_antisymm
    · by_contra! hb
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset ht).mp
        ((hw t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds hb))
      obtain ⟨s, hs, hv⟩ := (hit ω u hu.2).mp hu.1
      have hl : t ≤ s := Function.hittingBtwn_le_of_mem (f := fun r => V r ω) (A := Iio b) (t₁ := 1) hs.1 (show V s ω ∈ Iio b from hv)
      exact hv.not_ge (le_of_lt (show b < V s ω from hu' ⟨hl, hs.2⟩))
    · change b ≤ V t ω
      rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with hz | hz
      · rwa [← hz]
      obtain ⟨a, ha', hav⟩ := hleft t hz ht
      haveI := nhdsLT_neBot_of_exists_lt ⟨0, hz⟩
      refine le_trans (ge_of_tendsto ha' ?_) hav
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_of_not_gt (Function.notMem_of_lt_hittingBtwn (bot_le) (mem_Iio.mp hs)
        (f := fun r => V r ω) (A := Iio b) (t₁ := 1))


end Dot03Bridge
#print axioms Dot03Bridge.exact_downward_passage
