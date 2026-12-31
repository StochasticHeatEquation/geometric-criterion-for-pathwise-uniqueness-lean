import SheTheorem.StoppedField

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {τ : Ω → WithTop ℝ≥0} {x u : ℝ≥0 × Ω → ℝ}

/-- A strict lower bound on a left limit can be tested on countably
many earlier observations, with a strictly positive margin. -/
theorem left_test {s : ℝ≥0} (hs : 0 < s) {f : ℝ≥0 → ℝ} {v c : ℝ}
    (hl : Tendsto f (𝓝[<] s) (𝓝 v)) :
    c < v ↔ ∃ j n : ℕ, c < denseSeq ℝ j ∧ denseSeq ℝ≥0 n < s ∧
      ∀ k : ℕ, denseSeq ℝ≥0 n < denseSeq ℝ≥0 k →
        denseSeq ℝ≥0 k < s → denseSeq ℝ j < f (denseSeq ℝ≥0 k) := by
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  have hr : Dense (range (denseSeq ℝ)) := denseRange_denseSeq _
  constructor
  · intro hv
    obtain ⟨_,⟨j,rfl⟩,hj,hv'⟩ := hr.exists_between hv
    obtain ⟨a,ha,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).mp
      (hl (Ioi_mem_nhds hv'))
    obtain ⟨_,⟨n,rfl⟩,han,hns⟩ := hd.exists_between (show a < s from ha)
    exact ⟨j,n,hj,hns,fun k hk hks => hsub ⟨han.trans hk,hks⟩⟩
  · rintro ⟨j,n,hj,hn,hk⟩
    by_contra! hv
    obtain ⟨a,ha,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).mp
      (hl (Iio_mem_nhds (hv.trans_lt hj)))
    obtain ⟨_,⟨k,rfl⟩,hm,hks⟩ := hd.exists_between (max_lt (show a < s from ha) hn)
    exact (hk k ((le_max_right _ _).trans_lt hm) hks).not_ge
      (le_of_lt (hsub ⟨(le_max_left _ _).trans_lt hm,hks⟩))

/-- Predictability of the stopped pre-jump field from adaptation.
No continuity across the crossing and no knowledge of the future are used. -/
theorem stopped_left (ht : IsStoppingTime F τ)
    (hx : ∀ s, Measurable[F s] (fun ω => x (s,ω)))
    (hl : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      Tendsto (fun r => x (r,ω)) (𝓝[<] s) (𝓝 (u (s,ω)))) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω =>
      if 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2 then u p else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let A := {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2}
  have hA : MeasurableSet A := SheTheorem.predictable_stochasticInterval ht
  let t := denseSeq ℝ≥0
  let b := denseSeq ℝ
  let B (j n : ℕ) := (Ioi (t n) ×ˢ (univ : Set Ω)) ∩
    ⋂ k : ℕ, ⋂ (_ : t n < t k), (Ioi (t k) ×ˢ {ω | x (t k,ω) ≤ b j})ᶜ
  have hB (j n) : MeasurableSet (B j n) := by
    refine (measurableSet_predictable_Ioi_prod (𝓕 := F) MeasurableSet.univ).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    exact (measurableSet_predictable_Ioi_prod (𝓕 := F)
      (hx (t k) (show MeasurableSet (Iic (b j)) from measurableSet_Iic))).compl
  apply measurable_of_Ioi
  intro c
  let U := ⋃ j : ℕ, ⋃ (_ : c < b j), ⋃ n : ℕ, B j n
  have hU : MeasurableSet U := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion (hB j)
  have hu (p : ℝ≥0 × Ω) (hp : p ∈ A) : c < u p ↔ p ∈ U := by
    rw [left_test hp.1 (hl p.2 p.1 hp.1 hp.2)]
    simp only [U, B, mem_iUnion, mem_inter_iff, mem_iInter, mem_prod, mem_Ioi, mem_univ, and_true,
      mem_compl_iff, mem_ofPred_eq, not_and, not_le, b, t]
    constructor
    · rintro ⟨j,n,hj,hn,hk⟩
      exact ⟨j,hj,n,hn,hk⟩
    · rintro ⟨j,hj,n,hn,hk⟩
      exact ⟨j,n,hj,hn,hk⟩
  convert (hA.inter hU).union (hA.compl.inter
    (show MeasurableSet { _p : ℝ≥0 × Ω | c < 0 } from by
      by_cases h : c < 0 <;> simp [h])) using 1
  ext p
  by_cases hp : p ∈ A
  · have h : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2 := hp
    simp only [mem_preimage, mem_Ioi, ite_eq_left h, mem_union, mem_inter_iff, hp,
      mem_compl_iff, not_true, false_and, or_false, true_and]
    exact hu p hp
  · have h : ¬ (0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2) := hp
    simp only [mem_preimage, mem_Ioi, ite_eq_right h, mem_union, mem_inter_iff, hp,
      mem_compl_iff, not_false_eq_true, false_and, false_or, true_and, mem_ofPred_eq]

#print axioms stopped_left
end Unified.Theory13
