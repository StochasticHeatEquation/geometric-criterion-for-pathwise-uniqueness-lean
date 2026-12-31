import Window8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

def alarm (m : ℕ) (z a b c : ℝ) :=
  z < 1/((m:ℝ)+1) ∨ (m:ℝ)+1 < max a (max b c)

theorem alarm_right (m : ℕ) (z a b c : ℝ → ℝ) (s : ℝ)
    (hz : ContinuousWithinAt z (Ici s) s) (ha : ContinuousWithinAt a (Ici s) s)
    (hb : ContinuousWithinAt b (Ici s) s) (hc : ContinuousWithinAt c (Ici s) s)
    (h : alarm m (z s) (a s) (b s) (c s)) :
    ∀ᶠ t in 𝓝[≥] s, alarm m (z t) (a t) (b t) (c t) := by
  rcases h with h|h
  · exact (hz.eventually (Iio_mem_nhds h)).mono (fun _ ht => Or.inl ht)
  exact ((ha.max (hb.max hc)).eventually (Ioi_mem_nhds h)).mono (fun _ ht => Or.inr ht)

theorem rational_clock {T t : ℝ} (hT : 0 ≤ T) (m : ℕ) (z a b c : ℝ → ℝ)
    (right : ∀ s ∈ Ico 0 T, alarm m (z s) (a s) (b s) (c s) →
      ∀ᶠ r in 𝓝[≥] s, alarm m (z r) (a r) (b r) (c r)) :
    commonClock T z a b c m < t ↔ T < t ∨ ∃ q : ℚ, (q:ℝ) ∈ Icc 0 T ∧
      (q:ℝ) < t ∧ alarm m (z q) (a q) (b q) (c q) := by
  let S := insert T {s ∈ Icc 0 T | alarm m (z s) (a s) (b s) (c s)}
  have low : BddBelow S := by
    refine ⟨0,?_⟩
    intro u hu
    rcases hu with rfl|hu
    · exact hT
    exact hu.1.1
  change sInf S < t ↔ _
  constructor
  · intro h
    by_cases e : T < t
    · exact Or.inl e
    obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨T,mem_insert _ _⟩) h
    rcases hs with rfl|⟨hs,g⟩
    · exact (e hst).elim
    have hsT := hst.trans_le (le_of_not_gt e)
    obtain ⟨u,hsu,hu⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (right s ⟨hs.1,hsT⟩ g)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hsu hst)
    have qt := (lt_min_iff.mp hq').2
    exact Or.inr ⟨q,⟨hs.1.trans hq.le,qt.le.trans (le_of_not_gt e)⟩,qt,
      hu ⟨hq.le,(lt_min_iff.mp hq').1⟩⟩
  rintro (h|⟨q,hq,ht,he⟩)
  · exact (csInf_le low (show T ∈ S from mem_insert _ _)).trans_lt h
  exact (csInf_le low (show (q:ℝ) ∈ S from Or.inr ⟨hq,he⟩)).trans_lt ht

theorem clock_measurable {X : Type*} [MeasurableSpace X] (W : Window X) (m : ℕ)
    (hz : ∀ q : ℚ, Measurable (fun u => W.Z u q))
    (ha : ∀ q : ℚ, Measurable (fun u => W.mass u q))
    (hb : ∀ q : ℚ, Measurable (fun u => W.Aj u q))
    (hc : ∀ q : ℚ, Measurable (fun u => W.A₂ u q))
    (right : ∀ u, ∀ s ∈ Ico 0 W.T,
      alarm m (W.Z u s) (W.mass u s) (W.Aj u s) (W.A₂ u s) →
      ∀ᶠ r in 𝓝[≥] s, alarm m (W.Z u r) (W.mass u r) (W.Aj u r) (W.A₂ u r)) :
    Measurable (W.τ m) := by
  apply measurable_of_Iio
  intro t
  have e : W.τ m ⁻¹' Iio t =
      {u : X | W.T < t} ∪ ⋃ q : ℚ, {u : X | (q:ℝ) ∈ Icc 0 W.T ∧ (q:ℝ) < t} ∩
       {u | alarm m (W.Z u q) (W.mass u q) (W.Aj u q) (W.A₂ u q)} := by
    ext u
    simp only [mem_preimage,mem_Iio,Window.τ,mem_union,mem_setOf_eq,mem_iUnion,mem_inter_iff]
    rw [rational_clock W.hT m _ _ _ _ (right u)]
    simp only [and_assoc]
  rw [e]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion (fun q => (MeasurableSet.const _).inter ?_))
  exact (measurableSet_lt (hz q) (measurable_const (a := 1/((m:ℝ)+1)))).union
    (measurableSet_lt (measurable_const (a := (m:ℝ)+1)) ((ha q).max ((hb q).max (hc q))))
#print axioms clock_measurable
end Gen.Par