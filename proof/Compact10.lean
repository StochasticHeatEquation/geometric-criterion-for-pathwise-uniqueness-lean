import Path10
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)


-- On any live prefix, a positive left limit is needed even at times with upward jumps.
theorem compact_lower {T : ℝ} (f : ℝ → ℝ)
    (positive : ∀ t ∈ Icc 0 T, 0 < f t)
    (right : ∀ t ∈ Ico 0 T, ContinuousWithinAt f (Ici t) t)
    (left : ∀ t ∈ Ioc 0 T, ∃ l > 0, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ∃ z > 0, ∀ t ∈ Icc 0 T, z ≤ f t := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ z > 0, ∀ t ∈ s, z ≤ f t)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨z,hz,b⟩
    exact ⟨z,hz,fun u hu => b u (h hu)⟩
  · rintro s t ⟨z,hz,b⟩ ⟨v,hv,c⟩
    refine ⟨min z v,lt_min hz hv,?_⟩
    rintro u (hu|hu)
    · exact (min_le_left _ _).trans (b u hu)
    · exact (min_le_right _ _).trans (c u hu)
  intro t ht
  have ll : ∃ z > 0, ∀ᶠ u in 𝓝[Icc 0 T ∩ Iio t] t, z ≤ f u := by
    rcases ht.1.eq_or_lt with e|e
    · refine ⟨1,one_pos,?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact False.elim ((mem_Iio.mp hu.2).not_ge (e.ge.trans hu.1.1))
    obtain ⟨l,hl,g⟩ := left t ⟨e,ht.2⟩
    refine ⟨l/2,half_pos hl,?_⟩
    have h := g.eventually (Ioi_mem_nhds (half_lt_self hl))
    exact (h.filter_mono (nhdsWithin_mono _ inter_subset_right)).mono (fun _ hx => (mem_Ioi.mp hx).le)
  have rr : ∃ z > 0, ∀ᶠ u in 𝓝[Icc 0 T ∩ Ici t] t, z ≤ f u := by
    have hp := positive t ht
    rcases ht.2.eq_or_lt with e|e
    · refine ⟨f t,hp,?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have eu : t = u := le_antisymm hu.2 (hu.1.2.trans e.ge)
      exact le_of_eq (congrArg f eu)
    refine ⟨f t/2,half_pos hp,?_⟩
    have h := (right t ⟨ht.1,e⟩).eventually (Ioi_mem_nhds (half_lt_self hp))
    exact (h.filter_mono (nhdsWithin_mono _ inter_subset_right)).mono (fun _ hx => (mem_Ioi.mp hx).le)
  obtain ⟨z,hz,b⟩ := ll
  obtain ⟨v,hv,c⟩ := rr
  refine ⟨{u | min z v ≤ f u},?_,min z v,lt_min hz hv,fun _ hu => hu⟩
  rw [← nhdsWithinLT_sup_nhdsWithinGE t]
  exact ⟨b.mono (fun _ h => (min_le_left _ _).trans h),
    c.mono (fun _ h => (min_le_right _ _).trans h)⟩

theorem compact_upper {T : ℝ} (f : ℝ → ℝ)
    (right : ∀ t ∈ Ico 0 T, ContinuousWithinAt f (Ici t) t)
    (left : ∀ t ∈ Ioc 0 T, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ∃ K, ∀ t ∈ Icc 0 T, f t ≤ K := by
  have l : ∀ t ∈ Ioc 0 T, ∃ z > 0,
      Tendsto (fun s => exp (-f s)) (𝓝[<] t) (𝓝 z) := by
    intro t ht
    obtain ⟨z,hz⟩ := left t ht
    exact ⟨exp (-z),exp_pos _,Real.continuous_exp.continuousAt.tendsto.comp hz.neg⟩
  obtain ⟨z,hz,h⟩ := compact_lower (T := T) (fun t => exp (-f t))
    (fun _ _ => exp_pos _) (fun t ht => Real.continuous_exp.continuousAt.tendsto.comp (right t ht).tendsto.neg) l
  refine ⟨-Real.log z,fun t ht => ?_⟩
  have g := Real.log_le_log hz (h t ht)
  rw [Real.log_exp] at g
  linarith

namespace Window
variable {X : Type*} (W : Window X)
theorem ending_cadlag (u : X) (hs : W.s u < W.T)
    (rz : ∀ t ∈ Ico 0 W.T, ContinuousWithinAt (W.Z u) (Ici t) t)
    (rm : ∀ t ∈ Ico 0 W.T, ContinuousWithinAt (W.mass u) (Ici t) t)
    (lm : ∀ t ∈ Ioc 0 W.T, ∃ l : ℝ, Tendsto (W.mass u) (𝓝[<] t) (𝓝 l))
    (ja : MonotoneOn (W.Aj u) (Icc 0 W.T)) (sq : MonotoneOn (W.A₂ u) (Icc 0 W.T))
    (alive : ∀ t ∈ Icc 0 W.T, 0 < (W.path u t).z →
      (∀ s ∈ Icc 0 t, 0 < W.Z u s) ∧
      (∀ s ∈ Ioc 0 t, ∃ l > 0, Tendsto (W.Z u) (𝓝[<] s) (𝓝 l)))
    (left : ∀ L ∈ Icc 0 W.T, ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u L).z ∧
      Tendsto (fun r => (W.path u r).z) (𝓝[<] L) (𝓝 l)) :
    W.Ending u := by
  refine W.ending_of_bounds u hs ?_ ?_ rz left
  · obtain ⟨K,hK⟩ := compact_upper (W.mass u) rm lm
    have g : W.T ∈ Icc 0 W.T := ⟨W.hT,le_rfl⟩
    exact ⟨max K (max (W.Aj u W.T) (W.A₂ u W.T)),fun r hr =>
      max_le_max (hK r hr) (max_le_max (ja hr g hr.2) (sq hr g hr.2))⟩
  intro t ht h
  exact compact_lower (W.Z u) (alive t ht h).1
    (fun s hst => rz s ⟨hst.1,hst.2.trans_le ht.2⟩) (alive t ht h).2
end Window
#print axioms compact_lower
#print axioms compact_upper
#print axioms Window.ending_cadlag
end Gen.Par
