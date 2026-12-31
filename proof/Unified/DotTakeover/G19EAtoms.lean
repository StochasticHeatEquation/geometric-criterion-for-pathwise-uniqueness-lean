import Unified.DotTakeover.G19EFibre
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Stable
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology ProbabilityTheory
noncomputable section
namespace SHEUnified.Group19.B50
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}
  {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
  {J : Filtration ℝ≥0 l}
  {E : Type*} [e : MeasurableSpace E] {Y : Ω → E} {Z : Λ → E}
  {C : Type*} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  {cloud : Ω → C} {rain : C → Measure Point}

variable {N : Measure Point} {V U : Set Point}

/-- One sample, with all its times and atoms on a single full event. -/
structure RainOK (a : Stable.Index) (N : Measure Point) : Prop where
  supported : ∀ᵐ p ∂N, N {p} ≠ 0
  single : ∀ p, N {p} ≠ 0 → N {p} = 1
  positive : ∀ p, N {p} ≠ 0 → 0 < p.2.2
  separate : ∀ p q : Point, N {p} ≠ 0 → N {q} ≠ 0 → p.1 = q.1 → p = q
  finite : ∀ n, N (exhaustion a n).carrier ≠ ∞

theorem atom_enters (a : Stable.Index) (p : Point) :
    ∀ᶠ n in atTop, p ∈ (exhaustion a n).carrier := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact (eventually_ge_atTop k).mono fun _ h => monotone_spanningSets _ h hk

theorem rain_ok (D : MarkedPRM a P F) : ∀ᵐ w ∂P, RainOK a (D.N w) := by
  filter_upwards [D.atomic_support,D.all_atoms_ge_one,D.all_atoms_positive,
      D.finite_on_exhaustion,ae_all_iff.mpr (fun n => simple_time D (exhaustion a n))]
    with w hs hg hp hf ht
  refine ⟨hs,?_,hp,?_,fun n => (hf n).ne⟩
  · intro p h
    obtain ⟨k,hk⟩ := (atom_enters a p).exists
    exact le_antisymm ((measure_mono (singleton_subset_iff.mpr
      (show p ∈ {q : Point | q.1 = p.1} ∩ (exhaustion a k).carrier from
        ⟨rfl,hk⟩))).trans (ht k p.1)) (hg p h)
  intro p q h₁ h₂ he
  by_contra hn
  obtain ⟨k,hk,hl⟩ := ((atom_enters a p).and (atom_enters a q)).exists
  have hsub : ({p} : Set Point) ∪ {q} ⊆
      {r : Point | r.1 = p.1} ∩ (exhaustion a k).carrier :=
    union_subset (singleton_subset_iff.mpr ⟨rfl,hk⟩) (singleton_subset_iff.mpr ⟨he.symm,hl⟩)
  have hb := (measure_mono hsub).trans (ht k p.1)
  rw [measure_union (Set.disjoint_singleton.mpr hn) (measurableSet_singleton q)] at hb
  exact (by norm_num : ¬ (1:ℝ≥0∞)+1 ≤ 1) ((add_le_add (hg p h₁) (hg q h₂)).trans hb)

theorem avoid_mark (D : MarkedPRM a P F) (z : ℝ) :
    ∀ᵐ w ∂P, ∀ p : Point, D.N w {p} ≠ 0 → p.2.2 ≠ z := by
  let U : Set Point := univ ×ˢ univ ×ˢ {z}
  have hm : MeasurableSet U := MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (measurableSet_singleton _))
  have hz : marks a {z} = 0 := by unfold marks; exact measure_singleton z
  have hu : intensity a U = 0 := by unfold U; rw [intensity_rectangle,hz,mul_zero,mul_zero]
  filter_upwards [D.N_null_of_intensity_null hm hu] with w hw p hp he
  exact hp (measure_mono_null (show {p} ⊆ U from singleton_subset_iff.mpr ⟨mem_univ _,mem_univ _,he⟩) hw)

def Atoms (N : Measure Point) (V : Set Point) (S : Finset Point) : Prop :=
  ∀ p : Point, p ∈ S ↔ p ∈ V ∧ N {p} ≠ 0

theorem RainOK.mass (h : RainOK a N) {S : Finset Point}
    (hs : ∀ p ∈ S, N {p} ≠ 0) : N (S : Set Point) = S.card := by
  classical
  have hd : PairwiseDisjoint (S : Set Point) (fun p => ({p} : Set Point)) := by
    intro p _ q _ hpq
    exact Set.disjoint_singleton.mpr hpq
  have he : (S : Set Point) = ⋃ p ∈ S, ({p} : Set Point) := by ext; simp
  rw [he,measure_biUnion_finset hd (fun p _ => measurableSet_singleton p)]
  exact (Finset.sum_congr rfl (fun p hp => h.single p (hs p hp))).trans (by simp)

theorem RainOK.enumerate (h : RainOK a N) (hf : N V ≠ ∞) :
    ∃ S, Atoms N V S := by
  classical
  let H := {p : Point | p ∈ V ∧ N {p} ≠ 0}
  have he : H.Finite := by
    by_contra hinf
    obtain ⟨k,hk⟩ := exists_nat_gt (N V).toReal
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have hle : N (s : Set Point) ≤ N V := measure_mono fun p hp => (hs hp).1
    rw [h.mass (fun _ hp => (hs hp).2),hc] at hle
    have hf' := ENNReal.toReal_mono hf hle
    exact hk.not_ge (by simpa using hf')
  exact ⟨he.toFinset,fun p => by simp [H]⟩

theorem Atoms.congr (h : RainOK a N) {S : Finset Point} (he : Atoms N V S) :
    V =ᵐ[N] (S : Set Point) := by
  filter_upwards [h.supported] with p hp
  exact ⟨fun hv => (he p).mpr ⟨hv,hp⟩,fun hs => ((he p).mp hs).1⟩

theorem Atoms.mass (h : RainOK a N) {S : Finset Point} (he : Atoms N V S) :
    N V = S.card :=
  (measure_congr (Atoms.congr h he)).trans (h.mass (fun p hp => ((he p).mp hp).2))

theorem Atoms.sum (h : RainOK a N) {S : Finset Point} (he : Atoms N V S)
    {f : Point → ℝ} (hf : IntegrableOn f V N) :
    (∫ p in V, f p ∂N) = ∑ p ∈ S, f p := by
  have eq := Atoms.congr h he
  have hi : IntegrableOn f (S : Set Point) N := by
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set eq]
    exact hf
  rw [setIntegral_congr_set eq,setIntegral_finset S hi]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp [measureReal_def,h.single p ((he p).mp hp).2]

theorem Atoms.cut {S : Finset Point} (he : Atoms N V S)
    (U : Set Point) [DecidablePred (· ∈ U)] :
    Atoms N (V ∩ U) (S.filter (· ∈ U)) := by
  intro p
  rw [Finset.mem_filter,he p,mem_inter_iff]
  tauto

end SHEUnified.Group19.B50
end

#check @SHEUnified.Group19.B50.RainOK
#print axioms SHEUnified.Group19.B50.RainOK
#check @SHEUnified.Group19.B50.atom_enters
#print axioms SHEUnified.Group19.B50.atom_enters
#check @SHEUnified.Group19.B50.rain_ok
#print axioms SHEUnified.Group19.B50.rain_ok
#check @SHEUnified.Group19.B50.avoid_mark
#print axioms SHEUnified.Group19.B50.avoid_mark
#check @SHEUnified.Group19.B50.Atoms
#print axioms SHEUnified.Group19.B50.Atoms
#check @SHEUnified.Group19.B50.RainOK.mass
#print axioms SHEUnified.Group19.B50.RainOK.mass
#check @SHEUnified.Group19.B50.RainOK.enumerate
#print axioms SHEUnified.Group19.B50.RainOK.enumerate
#check @SHEUnified.Group19.B50.Atoms.congr
#print axioms SHEUnified.Group19.B50.Atoms.congr
#check @SHEUnified.Group19.B50.Atoms.mass
#print axioms SHEUnified.Group19.B50.Atoms.mass
#check @SHEUnified.Group19.B50.Atoms.sum
#print axioms SHEUnified.Group19.B50.Atoms.sum
#check @SHEUnified.Group19.B50.Atoms.cut
#print axioms SHEUnified.Group19.B50.Atoms.cut
