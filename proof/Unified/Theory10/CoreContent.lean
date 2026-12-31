import Unified.Theory10.RingCores

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

/-- Compactness is used on closures, finite subadditivity on the original
ring. This works even when the closures themselves are not ring members. -/
theorem core_continuity (m : AddContent ℝ≥0∞ ringSets)
    (hr : ∀ s ∈ ringSets, ∀ ε : ℝ≥0∞, 0 < ε → ∃ t ∈ cores s, m (s \ t) ≤ ε)
    {s : ℕ → Set ℝ} (hs : ∀ i, s i ∈ ringSets) (ha : Antitone s)
    (hz : ⋂ n, s n = ∅) : Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ,hp,hd⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose t ht he using fun i => hr _ (hs i) (δ i) (by exact_mod_cast hp i)
  have hc : (⋂ i, closure (t i)) = ∅ := by
    apply eq_empty_of_subset _ hz
    exact iInter_mono fun i => (ht i).2.2
  obtain ⟨N,hN⟩ := isCompactSystem_isCompact ℝ (fun i => closure (t i))
    (fun i => (ht i).2.1) hc
  let d := Finset.range (N+1)
  have hr' (i : ℕ) := ring_alg.sdiff_mem (hs i) (ht i).1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsub : s n ⊆ ⋃ i ∈ d, s i \ t i := by
    intro x hx
    by_contra h
    have hm : x ∈ dissipate (fun i => closure (t i)) N := by
      refine mem_dissipate.mpr fun i hi => subset_closure ?_
      by_contra hxt
      exact h (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
        ha (hi.trans hn) hx,hxt⟩)
    rw [hN] at hm
    exact hm
  refine (addContent_mono ring_alg.isSetRing.isSetSemiring (hs n)
    (ring_alg.biUnion_mem d (fun i _ => hr' i)) hsub).trans ?_
  exact (addContent_biUnion_le ring_alg.isSetRing (fun i _ => hr' i)).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans ((sum_le_tsum _).trans hd.le))

structure CoreContent (r : Set ℝ → ℝ) : Prop where
  empty : r ∅ = 0
  pos : ∀ s ∈ ringSets, 0 ≤ r s
  add : ∀ s ∈ ringSets, ∀ t ∈ ringSets, Disjoint s t → r (s ∪ t) = r s + r t
  inner : ∀ s ∈ ringSets, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ t ∈ cores s, ENNReal.ofReal (r (s \ t)) ≤ ε

theorem core_extension {r : Set ℝ → ℝ} (h : CoreContent r) :
    ∃ μ : FiniteMeasure ℝ, ∀ s ∈ ringSets, μ.toMeasure s = ENNReal.ofReal (r s) := by
  let m := ring_alg.isSetRing.addContent_of_union (fun s => ENNReal.ofReal (r s))
    (by simp [h.empty]) (fun {s t} hs ht hd => by
      rw [h.add s hs t ht hd,ENNReal.ofReal_add (h.pos s hs) (h.pos t ht)])
  have hσ : m.IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum ring_alg.isSetRing
    intro f hf hu hd
    exact addContent_iUnion_eq_sum_of_tendsto_zero ring_alg.isSetRing m
      (fun _ _ => ENNReal.ofReal_ne_top) (fun _ hs ha hz => core_continuity m h.inner hs ha hz)
      hf hu hd
  let μ := m.measure ring_alg.isSetRing.isSetSemiring ring_gen.le hσ
  have he (s : Set ℝ) (hs : s ∈ ringSets) : μ s = ENNReal.ofReal (r s) :=
    m.measure_eq ring_alg.isSetRing.isSetSemiring ring_gen hσ hs
  exact ⟨⟨μ,⟨by rw [he _ ring_alg.univ_mem]; exact ENNReal.ofReal_lt_top⟩⟩,he⟩

end Unified.Theory10
