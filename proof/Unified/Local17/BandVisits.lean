import Unified.Local17.DropMartingale
/- Replay of 24c8b2aa BandVisits. -/

/- A first visit estimate using only deterministic times. Sort every finite
set of observations by time, then take a countable union. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

variable {l u : ℝ} {T : ℝ≥0}

noncomputable def noDown (T : ℝ≥0) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ t ≤ T, ∀ c > f t, ∀ᶠ s in 𝓝[<] t, f s < c

theorem denseBandVisit {f : ℝ≥0 → ℝ} (rc : IsRightContinuous f) (nd : noDown T f)
    (lu : l < u) (start : u ≤ f 0) {t : ℝ≥0} (ht : t ≤ T) (last : f t ≤ l) :
    ∃ j : ℕ, denseSeq ℝ≥0 j < T ∧ f (denseSeq ℝ≥0 j) ∈ Ioo l u := by
  let A := {s : ℝ≥0 | f s ≤ l}
  let τ := sInf A
  have nt : A.Nonempty := ⟨t,last⟩
  have before : τ ≤ T := (csInf_le (OrderBot.bddBelow A) (show t ∈ A from last)).trans ht
  have tl : f τ ≤ l := by
    by_contra! h
    obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((rc τ).eventually (lt_mem_nhds h))
    obtain ⟨s,hs,hsb⟩ := exists_lt_of_csInf_lt nt hb
    rcases (show τ ≤ s from csInf_le (OrderBot.bddBelow A) hs).eq_or_lt with e|e
    · exact h.not_ge (show f τ ≤ l from e.symm ▸ hs)
    · exact (show l < f s from hsub ⟨e,hsb⟩).not_ge hs
  have pos : 0 < τ := pos_of_ne_zero (by
    intro e
    rw [e] at tl
    exact lu.not_ge (start.trans tl))
  have := nhdsLT_neBot_of_exists_lt ⟨0,pos⟩
  obtain ⟨s,hs,hu⟩ := ((show ∀ᶠ s in 𝓝[<] τ, s < τ from self_mem_nhdsWithin).and (nd τ before u (tl.trans_lt lu))).exists
  have sl : l < f s := lt_of_not_ge fun h =>
    (show s < τ from hs).not_ge (csInf_le (OrderBot.bddBelow A) (show s ∈ A from h))
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((rc s).eventually (Ioo_mem_nhds sl hu))
  obtain ⟨j,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min (show s < b from hb) ((show s < τ from hs).trans_le before)))
  exact ⟨j,(lt_min_iff.mp hj.2).2,hsub ⟨hj.1,(lt_min_iff.mp hj.2).1⟩⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}

theorem unionOfObservations {t : ℕ → ℝ≥0} {B : ℕ → Set Ω}
    (mb : ∀ n, MeasurableSet[F (t n)] (B n)) (ig : Integrable g P)
    (obs : ∀ n, ∀ E ⊆ B n, MeasurableSet[F (t n)] E → (∫ w in E, g w ∂P) ≤ 0) :
    (∫ w in ⋃ n, B n, g w ∂P) ≤ 0 := by
  let A (s : Finset ℕ) := ⋃ n ∈ s, B n
  have fin (s : Finset ℕ) : (∫ w in A s, g w ∂P) ≤ 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|ne
      · simp [A]
      obtain ⟨n,hn,top⟩ := s.exists_max_image t ne
      let r := s.erase n
      have ma : MeasurableSet[F (t n)] (A r) :=
        MeasurableSet.biUnion r.countable_toSet fun j hj =>
          F.mono (top j (Finset.mem_erase.mp hj).2) _ (mb j)
      have e : A s = A r ∪ (B n \ A r) := by
        rw [show A r ∪ (B n \ A r) = A r ∪ B n by ext; simp]
        ext w
        simp only [A,mem_iUnion,mem_union,r,Finset.mem_erase]
        constructor
        · rintro ⟨j,hj,h⟩
          by_cases jn : j = n
          · exact .inr (jn ▸ h)
          exact .inl ⟨j,⟨jn,hj⟩,h⟩
        · rintro (⟨j,⟨_,hj⟩,h⟩|h)
          · exact ⟨j,hj,h⟩
          · exact ⟨n,hn,h⟩
      have md := (mb n).diff ma
      rw [e,setIntegral_union disjoint_sdiff_right (F.le _ _ md) ig.integrableOn ig.integrableOn]
      exact add_nonpos (ih r (Finset.erase_ssubset hn)) (obs n _ sdiff_subset md)
  let U (n : ℕ) := A (Finset.range n)
  have me (n) : MeasurableSet (U n) :=
    MeasurableSet.biUnion (Finset.range n).countable_toSet fun i _ => F.le _ _ (mb i)
  have mo : Monotone U := fun _ _ le =>
    iUnion₂_subset fun j h => subset_iUnion₂_of_subset j (Finset.range_mono le h) Subset.rfl
  have e : (⋃ n, U n) = ⋃ n, B n := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => iUnion₂_subset fun i _ => subset_iUnion _ i
    exact iUnion_subset fun n => subset_iUnion_of_subset (n+1)
      (subset_iUnion₂_of_subset n (Finset.mem_range.mpr (Nat.lt_succ_self n)) Subset.rfl)
  rw [← e]
  exact le_of_tendsto (tendsto_setIntegral_of_monotone me mo ig.integrableOn)
    (Eventually.of_forall fun n => fin (Finset.range n))

noncomputable def visited (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l u : ℝ) : Set Ω :=
  ⋃ j : ℕ, {w | denseSeq ℝ≥0 j < T ∧ H (denseSeq ℝ≥0 j) w ∈ Ioo l u}

theorem visitBound (ad : Adapted F H) (ig : Integrable g P)
    (obs : ∀ t < T, ∀ E, MeasurableSet[F t] E →
      (∀ w ∈ E, H t w ∈ Ioo l u) → (∫ w in E, g w ∂P) ≤ 0) :
    (∫ w in visited H T l u, g w ∂P) ≤ 0 := by
  apply unionOfObservations (F:=F) (t:=denseSeq ℝ≥0) _ ig
  · intro j E sub me
    rcases E.eq_empty_or_nonempty with rfl|⟨w,hw⟩
    · simp
    exact obs _ (sub hw).1 E me fun _ hw => (sub hw).2
  · exact fun j => (MeasurableSet.const _).inter (ad _ measurableSet_Ioo)

end Unified.Local17.Bands

#check Unified.Local17.Bands.noDown
#print axioms Unified.Local17.Bands.noDown
#check Unified.Local17.Bands.denseBandVisit
#print axioms Unified.Local17.Bands.denseBandVisit
#check Unified.Local17.Bands.unionOfObservations
#print axioms Unified.Local17.Bands.unionOfObservations
#check Unified.Local17.Bands.visited
#print axioms Unified.Local17.Bands.visited
#check Unified.Local17.Bands.visitBound
#print axioms Unified.Local17.Bands.visitBound
