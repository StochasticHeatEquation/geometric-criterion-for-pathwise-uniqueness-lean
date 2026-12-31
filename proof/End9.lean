import Path8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

namespace Window
variable {X : Type*} (W : Window X) (u : X)

theorem escape {t z K : ℝ} (ht : t ≤ W.T) (hz : 0 < z)
    (low : ∀ r ∈ Icc 0 t, z ≤ W.Z u r)
    (up : ∀ r ∈ Icc 0 W.T, max (W.mass u r) (max (W.Aj u r) (W.A₂ u r)) ≤ K) :
    ∃ m, t ≤ W.τ m u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max K (1/z))
  have he : 1/((m:ℝ)+1) ≤ z := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hm)
    nlinarith
  refine ⟨m,le_csInf ⟨W.T,mem_insert _ _⟩ ?_⟩
  intro r hr
  rcases hr with rfl|⟨hr,h⟩
  · exact ht
  by_contra! ht'
  rcases h with h|h
  · exact h.not_ge (he.trans (low r ⟨hr.1,ht'.le⟩))
  linarith [up r hr,(le_max_left _ _).trans_lt hm]

theorem ending_of_bounds (hs : W.s u < W.T)
    (up : ∃ K, ∀ r ∈ Icc 0 W.T, max (W.mass u r) (max (W.Aj u r) (W.A₂ u r)) ≤ K)
    (low : ∀ t ∈ Icc 0 W.T, 0 < (W.path u t).z →
      ∃ z > 0, ∀ r ∈ Icc 0 t, z ≤ W.Z u r)
    (right : ∀ t ∈ Ico 0 W.T, ContinuousWithinAt (W.Z u) (Ici t) t)
    (left : ∀ L ∈ Icc 0 W.T, ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u L).z ∧
      Tendsto (fun t => (W.path u t).z) (𝓝[<] L) (𝓝 l)) :
    W.Ending u := by
  let f := fun i => W.τ i u
  let L := ⨆ i, f i
  have hb (i : ℕ) : f i ∈ Icc 0 W.T := clock_bounds W.hT _ _ _ _ i
  have bd : BddAbove (Set.range f) := ⟨W.T,forall_mem_range.mpr (fun i => (hb i).2)⟩
  have hL : L ∈ Icc 0 W.T := ⟨(hb 0).1.trans (le_ciSup bd 0),ciSup_le (fun i => (hb i).2)⟩
  have hm : Monotone f := clock_mono W.hT _ _ _ _
  refine ⟨hs,L,tendsto_atTop_ciSup hm bd,?_,left L hL⟩
  rcases hL.2.eq_or_lt with e|e
  · exact Or.inl e
  right
  intro t ht
  by_contra hn
  obtain ⟨K,hK⟩ := up
  obtain ⟨z,hz,h⟩ := low t ⟨hL.1.trans ht.1,ht.2⟩ (lt_of_le_of_ne (W.path u t).nz (Ne.symm hn))
  have hZ : z/2 < W.Z u L := (half_lt_self hz).trans_le (h L ⟨hL.1,ht.1⟩)
  obtain ⟨a,ha,he⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((right L ⟨hL.1,e⟩).tendsto (Ioi_mem_nhds hZ))
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min ha e)
  have hy : ∀ r ∈ Icc 0 v, z/2 ≤ W.Z u r := by
    intro r hr
    rcases le_total r L with hl|hl
    · exact (half_lt_self hz).le.trans (h r ⟨hr.1,hl.trans ht.1⟩)
    exact (show z/2 < W.Z u r from he ⟨hl,hr.2.trans_lt (lt_min_iff.mp hv').1⟩).le
  obtain ⟨i,hi⟩ := W.escape u (lt_min_iff.mp hv').2.le (half_pos hz) hy hK
  exact hv.not_ge (hi.trans (le_ciSup bd i))
#print axioms ending_of_bounds
end Window
end Gen.Par
