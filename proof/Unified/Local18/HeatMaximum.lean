import Unified.Local18.FirstCrossing
import Mathlib.Probability.Martingale.Basic

/-! A maximal inequality on any countable set of lags. Charge a
running supremum equal to the barrier by first using every strictly
smaller threshold. No assumption of attained maxima is needed. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Unified.Local18

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ}

def aboveOn (H : ℝ≥0 → Ω → ℝ) (c : ℝ) (s : Finset ℝ≥0) : Set Ω :=
  ⋃ t ∈ s, {ω | c ≤ H t ω}

theorem finite_maximum (h : Martingale H F P) (c : ℝ) (T : ℝ≥0) (s : Finset ℝ≥0)
    (bound : ∀ t ∈ s, t ≤ T) :
    P.real (aboveOn H c s) * c ≤ ∫ ω in aboveOn H c s, H T ω ∂P := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [aboveOn]
  | insert t s lt ih =>
    let A := aboveOn H c s
    let B := {ω | c ≤ H t ω} \ A
    have ma : MeasurableSet[F t] A := by
      unfold A aboveOn
      apply MeasurableSet.biUnion s.countable_toSet
      intro u hu
      exact F.mono (lt u hu).le _ (measurableSet_le measurable_const
        (h.stronglyMeasurable u).measurable)
    have mb : MeasurableSet[F t] B :=
      (measurableSet_le measurable_const (h.stronglyMeasurable t).measurable).diff ma
    have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb => hb.2 ha
    have split : aboveOn H c (insert t s) = A ∪ B := by
      ext ω
      constructor
      · intro hw
        by_cases ha : ω ∈ A
        · exact Or.inl ha
        obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp hw
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact Or.inr ⟨e,ha⟩
        exact Or.inl (mem_iUnion₂.mpr ⟨i,hs,e⟩)
      rintro (hA | hB)
      · obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp hA
        exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_of_mem hi,e⟩
      exact mem_iUnion₂.mpr ⟨t,Finset.mem_insert_self t s,hB.1⟩
    have e : P.real B * c ≤ ∫ ω in B, H T ω ∂P := by
      rw [← h.setIntegral_eq (bound t (Finset.mem_insert_self t s)) mb,
        ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const c) (h.integrable t).integrableOn
        (F.le t _ mb) (fun ω hω => hω.1)
    rw [split, measureReal_union dis (F.le t _ mb), add_mul, setIntegral_union dis
      (F.le t _ mb) (h.integrable T).integrableOn (h.integrable T).integrableOn]
    exact add_le_add (ih fun u hu => bound u (Finset.mem_insert_of_mem hu)) e

theorem countable_maximum (h : Martingale H F P) (T : ℝ≥0) (hn : 0 ≤ᵐ[P] H T)
    (u : ℕ → ℝ≥0) (hu : ∀ i, u i ≤ T) (c : ℝ) :
    P.real {ω | ∃ i, c ≤ H (u i) ω} * c ≤ ∫ ω, H 0 ω ∂P := by
  classical
  let E := fun n => aboveOn H c ((Finset.range n).image u)
  have mono : Monotone E := by
    intro i j hij ω hw
    obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t, Finset.image_mono u (Finset.range_mono hij) ht, hw⟩
  have e : (⋃ n, E n) = {ω | ∃ i, c ≤ H (u i) ω} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨n,he⟩ := mem_iUnion.mp hw
      obtain ⟨t,ht,hh⟩ := mem_iUnion₂.mp he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,hh⟩
    rintro ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨u i,
      Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_self i)),hi⟩⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  have eq := h.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at eq
  rw [← e, eq]
  refine le_of_tendsto (lim.mul_const c) (Eventually.of_forall fun n => ?_)
  refine (finite_maximum h c T ((Finset.range n).image u) ?_).trans
    (setIntegral_le_integral (h.integrable T) hn)
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact hu i

theorem running_maximum (h : Martingale H F P) (T : ℝ≥0) (hn : 0 ≤ᵐ[P] H T)
    (u : ℕ → ℝ≥0) (hu : ∀ i, u i ≤ T) {E : Set Ω} {B : ℝ}
    (cross : ∀ c : ℝ, 0 < c → c < B → ∀ᵐ ω ∂P, ω ∈ E → ∃ i, c ≤ H (u i) ω) :
    P.real E * B ≤ ∫ ω, H 0 ω ∂P := by
  have eq := h.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at eq
  have pos := (integral_nonneg_of_ae hn).trans_eq eq.symm
  by_contra! bad
  have p : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg fun he => by
    rw [← he, zero_mul] at bad
    exact bad.not_ge pos
  obtain ⟨c,lo,hi⟩ := exists_between ((div_lt_iff₀' p).mpr bad)
  have pc := (div_nonneg pos p.le).trans_lt lo
  have sub : P.real E ≤ P.real {ω | ∃ i, c ≤ H (u i) ω} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    exact cross c pc hi
  exact ((div_lt_iff₀' p).mp lo).not_ge
    ((mul_le_mul_of_nonneg_right sub pc.le).trans (countable_maximum h T hn u hu c))

end Unified.Local18
