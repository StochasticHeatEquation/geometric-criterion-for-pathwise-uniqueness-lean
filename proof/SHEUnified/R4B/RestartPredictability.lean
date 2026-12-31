import SHEClosed.Conditional.Restart
import SheTheorem.StoppedField

/-! Restart fields on (Sᵢ,Sᵢ₊₁]. A restart reads its datum only after Sᵢ.
The elapsed-time coordinate takes values in (0,∞) itself. -/

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace SHEUnified.R4B

variable {Ω B E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    {F : Filtration ℝ≥0 m} {S T : Ω → WithTop ℝ≥0}

/-- The event may be read at S. Off this event send S to infinity before
subtracting the two predictable stochastic intervals. -/
theorem stopped_event (hs : IsStoppingTime F S) (ht : IsStoppingTime F T)
    {A : Set Ω} (ha : MeasurableSet[hs.measurableSpace] A) :
    MeasurableSet[F.predictable]
      {p : ℝ≥0 × Ω | (S p.2 < ↑p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ T p.2) ∧ p.2 ∈ A} := by
  classical
  let U : Ω → WithTop ℝ≥0 := fun ω => if ω ∈ A then S ω else ⊤
  have hu : IsStoppingTime F U := by
    intro t
    refine (((hs.measurableSet A).mp ha).2 t).congr ?_
    ext ω
    by_cases h : ω ∈ A
    · simp [U, h]
    · simp [U, h]
      exact (WithTop.coe_lt_top t).not_ge
  refine ((SheTheorem.predictable_stochasticInterval ht).diff
    (SheTheorem.predictable_stochasticInterval hu)).congr ?_
  ext ⟨s,ω⟩
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp,hr⟩, hn⟩
    have hlt : U ω < (s : WithTop ℝ≥0) := lt_of_not_ge (fun h => hn ⟨hp,h⟩)
    by_cases h : ω ∈ A
    · exact ⟨⟨by simpa [U,h] using hlt, hr⟩, h⟩
    · have he : U ω = ⊤ := ite_eq_right h
      rw [he] at hlt
      exact (hlt.not_ge le_top).elim
  · rintro ⟨⟨hl,hr⟩,h⟩
    have hp : 0 < s := WithTop.coe_lt_coe.mp
      (lt_of_le_of_lt (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ S ω from bot_le) hl)
    exact ⟨⟨hp,hr⟩,fun k => hl.not_ge (by simpa [U,h] using k.2)⟩

def window (S T : Ω → WithTop ℝ≥0) : Set ((ℝ≥0 × Ω) × ℝ) :=
  {p | S p.1.2 < ↑p.1.1 ∧ (p.1.1 : WithTop ℝ≥0) ≤ T p.1.2}

theorem window_measurable (hs : IsStoppingTime F S) (ht : IsStoppingTime F T) :
    MeasurableSet[F.predictable.prod (borel ℝ)] (window S T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := stopped_event hs ht (A := univ) MeasurableSet.univ
  simp only [mem_univ, and_true] at h
  exact h.preimage measurable_fst

/-- A strictly earlier extended time is finite, so the default is never used. -/
def elapsed (s : ℝ≥0) (r : WithTop ℝ≥0) (h : r < ↑s) : Ioi (0 : ℝ) :=
  ⟨(s : ℝ) - ((r.untopD 0 : ℝ≥0) : ℝ), sub_pos.mpr
    (NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp ((r.coe_untopD_le 0).trans_lt h)))⟩

def coordinates (S T : Ω → WithTop ℝ≥0) (Z : Ω → B) (p : window S T) :
    B × Ioi (0 : ℝ) × ℝ :=
  (Z p.val.1.2, elapsed p.val.1.1 (S p.val.1.2) p.property.1, p.val.2)

/-- The sample projection is measurable into the stopped σ-field on this
window. This also gives the restart time without a global finiteness assumption. -/
theorem coordinates_measurable (hs : IsStoppingTime F S) (ht : IsStoppingTime F T)
    {Z : Ω → B} (hz : Measurable[hs.measurableSpace] Z) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    Measurable (coordinates S T Z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hw : Measurable[inferInstance, hs.measurableSpace] (fun p : window S T => p.val.1.2) := by
    intro A ha
    have hfst : Measurable (fun p : window S T => p.val.1) :=
      measurable_fst.comp measurable_subtypeVal
    have h := (stopped_event hs ht ha).preimage hfst
    refine h.congr ?_
    ext p
    exact ⟨fun u => u.2, fun u => ⟨p.property,u⟩⟩
  have htime : Measurable (fun p : window S T => p.val.1.1) :=
    (SHEClosed.Conditional.Restart.time F).comp (measurable_fst.comp measurable_subtypeVal)
  have hstart : Measurable (fun p : window S T => (S p.val.1.2).untopD 0) :=
    (hs.measurable.untopD 0).comp hw
  have hd := (NNReal.continuous_coe.measurable.comp htime).sub
    (NNReal.continuous_coe.measurable.comp hstart)
  have he : Measurable (fun p : window S T =>
      elapsed p.val.1.1 (S p.val.1.2) p.property.1) := by
    unfold elapsed
    apply Measurable.subtype_mk
    exact hd
  exact (hz.comp hw).prodMk (he.prodMk (measurable_snd.comp measurable_subtypeVal))

variable {R : ℕ → Ω → WithTop ℝ≥0} {Z : ℕ → Ω → B}
    {a : ℕ → B × Ioi (0 : ℝ) × ℝ → E} {z : ℝ → E}

/-- An actual predictable representative, even for schedules that terminate
at infinity. Use the initial profile off the union. No compact-time
finiteness is needed to construct this extension. -/
theorem restart_exists (hs : ∀ i, IsStoppingTime F (R i))
    (hmono : ∀ ω, Monotone (fun i => R i ω))
    (hz : ∀ i, Measurable[(hs i).measurableSpace] (Z i))
    (ha : ∀ i, Measurable (a i)) (hinit : Measurable z) :
    ∃ v : (ℝ≥0 × Ω) × ℝ → E, Measurable[F.predictable.prod (borel ℝ)] v ∧
      (∀ ω y, v ((0,ω),y) = z y) ∧
      (∀ i ω (s : ℝ≥0) y (hl : R i ω < ↑s), (s : WithTop ℝ≥0) ≤ R (i+1) ω →
        v ((s,ω),y) = a i (Z i ω, elapsed s (R i ω) hl, y)) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let D := fun i => window (R i) (R (i+1))
  have hD : ∀ i, MeasurableSet (D i) :=
    fun i => window_measurable (hs i) (hs (i+1))
  let f : ∀ i, D i → E := fun i => a i ∘ coordinates (R i) (R (i+1)) (Z i)
  have hf : ∀ i, Measurable (f i) :=
    fun i => (ha i).comp (coordinates_measurable (hs i) (hs (i+1)) (hz i))
  have unique {i j : ℕ} {p} (hi : p ∈ D i) (hj : p ∈ D j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.1.not_ge (hi.2.trans (hmono p.1.2 (Nat.succ_le_of_lt h)))).elim
    · exact h
    · exact (hi.1.not_ge (hj.2.trans (hmono p.1.2 (Nat.succ_le_of_lt h)))).elim
  have agree : ∀ i j p (hi : p ∈ D i) (hj : p ∈ D j), f i ⟨p,hi⟩ = f j ⟨p,hj⟩ := by
    intro i j p hi hj
    obtain rfl := unique hi hj
    rfl
  let U := ⋃ i, D i
  let g : U → E := iUnionLift D f agree U Subset.rfl
  have hg : Measurable g := measurable_iUnionLift agree Subset.rfl hD hf
  let b : (Uᶜ : Set ((ℝ≥0 × Ω) × ℝ)) → E := fun p => z p.val.2
  have hb : Measurable b := hinit.comp (measurable_snd.comp measurable_subtypeVal)
  refine ⟨_, hg.dite hb (.iUnion hD), ?_, ?_⟩
  · intro ω y
    have h : ((0,ω),y) ∉ U := by
      intro hm
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      exact hi.1.not_ge bot_le
    exact dite_eq_right h
  · intro i ω s y hl hr
    have hi : ((s,ω),y) ∈ D i := ⟨hl,hr⟩
    have h : ((s,ω),y) ∈ U := mem_iUnion.mpr ⟨i,hi⟩
    rw [dite_eq_left h]
    exact iUnionLift_of_mem (S := D) (f := f) (hf := agree) (hT := Subset.rfl) ⟨_,h⟩ hi

omit m in
/-- Every positive finite time is covered, including an arrival time.
For an increasing sequence, escape of every bounded interval expresses
the absence of a finite accumulation time. -/
theorem window_cover (hzero : ∀ ω, R 0 ω = 0)
    (hu : ∀ ω (t : ℝ≥0), ∃ i, (t : WithTop ℝ≥0) < R i ω)
    (ω : Ω) {s : ℝ≥0} (hp : 0 < s) :
    ∃ i, R i ω < ↑s ∧ (s : WithTop ℝ≥0) ≤ R (i+1) ω := by
  classical
  have hx : ∃ i, (s : WithTop ℝ≥0) ≤ R i ω := (hu ω s).imp fun _ h => h.le
  have hn : Nat.find hx ≠ 0 := by
    intro hn
    have h := Nat.find_spec hx
    rw [hn,hzero] at h
    exact hp.not_ge (WithTop.coe_le_coe.mp h)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlt : i < Nat.find hx := hi.symm ▸ Nat.lt_succ_self i
  refine ⟨i,lt_of_not_ge (Nat.find_min hx hlt),?_⟩
  have h := Nat.find_spec hx
  rw [hi] at h
  exact h

/-- v8 restart-predictability. The two value equations specify the field
pointwise. The codomain can in particular be nonnegative reals. -/
theorem restart_predictability (hs : ∀ i, IsStoppingTime F (R i))
    (hzero : ∀ ω, R 0 ω = 0) (hmono : ∀ ω, Monotone (fun i => R i ω))
    (hu : ∀ ω (t : ℝ≥0), ∃ i, (t : WithTop ℝ≥0) < R i ω)
    (hz : ∀ i, Measurable[(hs i).measurableSpace] (Z i))
    (ha : ∀ i, Measurable (a i)) (hinit : Measurable z)
    (v : ℝ≥0 → Ω → ℝ → E) (h0 : ∀ ω y, v 0 ω y = z y)
    (hv : ∀ i ω (s : ℝ≥0) y (hl : R i ω < ↑s), (s : WithTop ℝ≥0) ≤ R (i+1) ω →
      v s ω y = a i (Z i ω, elapsed s (R i ω) hl, y)) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := by
  obtain ⟨w,hw,hw0,hwv⟩ := restart_exists hs hmono hz ha hinit
  convert hw using 1
  funext ⟨⟨s,ω⟩,y⟩
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h | hp
  · subst s
    exact (h0 ω y).trans (hw0 ω y).symm
  obtain ⟨i,hl,hr⟩ := window_cover hzero hu ω hp
  exact (hv i ω s y hl hr).trans (hwv i ω s y hl hr).symm

/-- Remove the infinite-time part before passing to the stopped σ-field. -/
theorem finite_trace (hs : IsStoppingTime F S) {A : Set Ω}
    (ha : ∀ t : ℝ≥0, MeasurableSet[F t] (A ∩ {ω | S ω ≤ ↑t})) :
    MeasurableSet[hs.measurableSpace] (A ∩ {ω | S ω ≠ ⊤}) := by
  refine (hs.measurableSet _).mpr ⟨?_,fun t => ?_⟩
  · have he : A ∩ {ω | S ω ≠ ⊤} =
        ⋃ n : ℕ, A ∩ {ω | S ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨hw,hfin⟩
        obtain ⟨s,he⟩ := WithTop.ne_top_iff_exists.mp hfin
        obtain ⟨n,hn⟩ := exists_nat_gt s
        refine ⟨n,hw,?_⟩
        rw [← he]
        exact WithTop.coe_le_coe.mpr hn.le
      · rintro ⟨n,hw,hn⟩
        exact ⟨hw,(hn.trans_lt (WithTop.coe_lt_top _)).ne⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => (le_iSup (fun t => F t) (n : ℝ≥0)) _ (ha n)
  · refine (ha t).congr ?_
    ext ω
    exact ⟨fun h => ⟨⟨h.1,(h.2.trans_lt (WithTop.coe_lt_top t)).ne⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩

/-- At infinity use a constant. On every active window the datum stays unchanged. -/
theorem finite_datum (hs : IsStoppingTime F S) {Z : Ω → B}
    (hz : ∀ C : Set B, MeasurableSet C → ∀ t : ℝ≥0,
      MeasurableSet[F t] ((Z ⁻¹' C) ∩ {ω | S ω ≤ ↑t})) (b : B) :
    ∃ W : Ω → B, Measurable[hs.measurableSpace] W ∧ ∀ ω, S ω ≠ ⊤ → W ω = Z ω := by
  classical
  refine ⟨fun ω => if S ω ≠ ⊤ then Z ω else b, ?_, fun ω h => ite_eq_left h⟩
  intro C hc
  by_cases h : b ∈ C
  · refine (finite_trace hs (hz _ hc.compl)).compl.congr ?_
    ext ω
    by_cases he : S ω = ⊤ <;> simp [he,h]
  · refine (finite_trace hs (hz _ hc)).congr ?_
    ext ω
    by_cases he : S ω = ⊤ <;> simp [he,h]

/-- Pointwise restart predictability under the finite-time tests alone.
No restriction on how Zᵢ is defined on {Rᵢ = ∞} is needed. -/
theorem restart_predictability_of_traces {R : ℕ → Ω → WithTop ℝ≥0}
    (hs : ∀ i, IsStoppingTime F (R i))
    (hzero : ∀ ω, R 0 ω = 0) (hmono : ∀ ω, Monotone (fun i => R i ω))
    (hu : ∀ ω (t : ℝ≥0), ∃ i, (t : WithTop ℝ≥0) < R i ω)
    {Z : ℕ → Ω → B}
    (hz : ∀ i (C : Set B), MeasurableSet C → ∀ t : ℝ≥0,
      MeasurableSet[F t] ((Z i ⁻¹' C) ∩ {ω | R i ω ≤ ↑t}))
    {a : ℕ → B × Ioi (0 : ℝ) × ℝ → E} (ha : ∀ i, Measurable (a i))
    {z : ℝ → E} (hinit : Measurable z)
    (v : ℝ≥0 → Ω → ℝ → E) (h0 : ∀ ω y, v 0 ω y = z y)
    (hv : ∀ i ω (s : ℝ≥0) y (hl : R i ω < ↑s), (s : WithTop ℝ≥0) ≤ R (i+1) ω →
      v s ω y = a i (Z i ω, elapsed s (R i ω) hl, y)) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_of_empty _
  | inr h =>
    choose W hw he using fun i => finite_datum (hs i) (hz i) (Z i h.some)
    refine restart_predictability hs hzero hmono hu hw ha hinit v h0 ?_
    intro i ω s y hl hr
    rw [he i ω (hl.trans (WithTop.coe_lt_top s)).ne]
    exact hv i ω s y hl hr

end SHEUnified.R4B
