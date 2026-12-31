import Unified.DotTakeover.B31.InitialHistory
import Actual.Usual
import Actual.Polish
import Actual.WhiteRealization
import Mathlib.Probability.HasCondDistrib

/-! Transfer of all cut independences to one conditional law. No countable
generation assumption on the conditioning sigma field. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open MeasurableSpace SHEClosed.Actual.Tight

theorem count_pi (E : Type*) [m : MeasurableSpace E] [CountablyGenerated E] :
    ∃ a : ℕ → Set E, IsPiSystem (range a) ∧ generateFrom (range a) = m ∧
      ∀ i, MeasurableSet (a i) := by
  let r := natGeneratingSequence E
  let c := fun s : Finset ℕ => ⋂ n ∈ s, r n
  have hc (s) : MeasurableSet (c s) :=
    MeasurableSet.biInter (s.finite_toSet.countable)
      (fun i _ => measurableSet_natGeneratingSequence (α:=E) i)
  obtain ⟨a,ha⟩ := (countable_range c).exists_eq_range ⟨c ∅,∅,rfl⟩
  have hm : ∀ i, MeasurableSet (a i) := by
    intro i
    obtain ⟨s,hs⟩ := show a i ∈ range c from by rw [ha]; exact mem_range_self i
    exact hs ▸ hc s
  refine ⟨a,?_,?_,hm⟩
  · rw [← ha]
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp [c,or_imp,forall_and]
  · refine le_antisymm (generateFrom_le (by rintro _ ⟨i,rfl⟩; exact hm i)) ?_
    refine (generateFrom_natGeneratingSequence E).ge.trans (generateFrom_mono ?_)
    rw [← ha]
    rintro _ ⟨i,rfl⟩
    exact ⟨{i},by simp [c,r]⟩

variable {Ω B E : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
    [mE : MeasurableSpace E] [sbE : StandardBorelSpace E] [neE : Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {L : Ω → B} {Y : Ω → E}

theorem cut (hL : Measurable[F 0] L) (hY : Measurable Y) {t : ℝ≥0}
    (A D : MeasurableSpace E) [@CountablyGenerated E A] [@CountablyGenerated E D]
    (ha : A ≤ mE) (hd : D ≤ mE) (hs : A.comap Y ≤ F t)
    (hi : Indep (F t) (D.comap Y) P) :
    ∀ᵐ b ∂P.map L, Indep A D (_mΩ:=mE)
      (@condDistrib Ω B E mE sbE neE m mB Y L P inferInstance b) := by
  obtain ⟨a,pa,ea,ma⟩ := @count_pi E A _
  obtain ⟨d,pd,ed,md⟩ := @count_pi E D _
  letI : MeasurableSpace E := mE
  have hg := @History.generators Ω B E m mB mE inferInstance inferInstance
    P inferInstance L Y F (D.comap Y) t
    hL hY hi a d
    (fun i => ha _ (ma i)) (fun i => hd _ (md i)) pa pd
    (fun i => hs _ ⟨_,ma i,rfl⟩) (fun i => ⟨_,md i,rfl⟩)
  rw [ea,ed] at hg
  exact hg.mono fun _ h => h.1

theorem marginal {V : Type*} [mV : MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (hL : Measurable[F 0] L) (hY : Measurable Y) {d : E → V} (hd : Measurable d)
    (hi : Indep (F 0) (mV.comap (d ∘ Y)) P) :
    ∀ᵐ b ∂P.map L, (condDistrib Y L P b).map d = P.map (d ∘ Y) := by
  have hm := (hL.mono (F.le _) le_rfl).aemeasurable (μ:=P)
  have hi' : IndepFun L (d ∘ Y) P := indep_of_indep_of_le hi hL.comap_le le_rfl
  have he := (indepFun_iff_condDistrib_ae_eq_const hm
    (hd.comp hY).aemeasurable).mp hi'
  filter_upwards [he,condDistrib_comp hm hY.aemeasurable hd] with b h h'
  rw [Kernel.map_apply _ hd] at h'
  exact h'.symm.trans (by simpa using h)

def cuts : Set ℝ≥0 := insert 0
  (range (fun p : Obs => start p.1 p.2) ∪ range (fun p : Obs => stop p.1 p.2))

theorem cuts_count : cuts.Countable :=
  ((countable_range _).union (countable_range _)).insert _

/-- Every coordinate active at t already occurs at its own activation time.
This includes the upper endpoints of raw cells. -/
theorem now_from_cuts (t : ℝ≥0) :
    now (id : State → State) t ≤
      ⨆ u : ↥(cuts ∩ Iic t), now (id : State → State) u.val := by
  let G := ⨆ u : ↥(cuts ∩ Iic t), now (id : State → State) u.val
  have hm (u : ↥(cuts ∩ Iic t)) : Measurable[G] (before u.val ∘ id) :=
    Measurable.of_comap_le (le_iSup (fun r : ↥(cuts ∩ Iic t) => now id r.val) u)
  change MeasurableSpace.comap (before t ∘ id) _ ≤ G
  apply Measurable.comap_le
  apply Measurable.prodMk
  · apply @Measurable.of_eval State Obs (fun _ => ℝ) G _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ start i c ≤ t
    · let u : ↥(cuts ∩ Iic t) :=
        ⟨start i c,Or.inr (Or.inl ⟨(i,c),rfl⟩),h.2⟩
      have hu : 2 ≤ c.1 ∧ start i c ≤ u.val := ⟨h.1,le_rfl⟩
      simpa only [Function.comp_def,before,pastField,ite_eq_left h,ite_eq_left hu] using
        (measurable_pi_apply (i,c)).comp (hm u).fst
    simp only [pastField,ite_eq_right h]
    exact measurable_const
  · apply @Measurable.of_eval State Obs (fun _ => ℝ) G _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ stop i c ≤ t
    · let u : ↥(cuts ∩ Iic t) :=
        ⟨stop i c,Or.inr (Or.inr ⟨(i,c),rfl⟩),h.2⟩
      have hu : 2 ≤ c.1 ∧ stop i c ≤ u.val := ⟨h.1,le_rfl⟩
      simpa only [Function.comp_def,before,pastRaw,ite_eq_left h,ite_eq_left hu] using
        (measurable_pi_apply (i,c)).comp (hm u).snd
    simp only [pastRaw,ite_eq_right h]
    exact measurable_const

theorem factors_all {Q : Measure State} [IsProbabilityMeasure Q]
    (h : ∀ u : ↥cuts, Indep (now id u.val) (later id u.val) Q) :
    Factors Q id := by
  intro t
  letI : Nonempty ↥(cuts ∩ Iic t) :=
    ⟨⟨0,Or.inl rfl,Set.mem_Iic.mpr (by positivity : (0 : ℝ≥0) ≤ t)⟩⟩
  have hi (u : ↥(cuts ∩ Iic t)) : Indep (now id u.val) (later id t) Q :=
    indep_of_indep_of_le (h ⟨u.val,u.property.1⟩) le_rfl (later_anti id u.property.2)
  have hb (u : ↥(cuts ∩ Iic t)) : now id u.val ≤ (inferInstance : MeasurableSpace State) :=
    (before_cont u.val).measurable.comap_le
  have hd : later id t ≤ (inferInstance : MeasurableSpace State) :=
    (after_cont t).measurable.comap_le
  have hm : Monotone (fun u : ↥(cuts ∩ Iic t) => now (id : State → State) u.val) :=
    fun _ _ hu => now_mono id hu
  exact indep_of_indep_of_le (indep_iSup_of_monotone hi hb hd hm) (now_from_cuts t) le_rfl

variable [Nonempty State] {Z : Ω → State}

theorem conditional_factors (hL : Measurable[F 0] L) (hz : Measurable Z)
    (hp : ∀ t, now Z t ≤ F t) (hi : ∀ t, Indep (F t) (later Z t) P) :
    ∀ᵐ b ∂P.map L, Factors (condDistrib Z L P b) id := by
  letI : Countable ↥cuts := cuts_count.to_subtype
  have step (u : ↥cuts) : ∀ᵐ b ∂P.map L,
      Indep (now id u.val) (later id u.val) (condDistrib Z L P b) := by
    haveI : @CountablyGenerated State (now id u.val) :=
      CountablyGenerated.comap (before u.val)
    haveI : @CountablyGenerated State (later id u.val) :=
      CountablyGenerated.comap (afterCut u.val)
    refine cut (m:=m) (mB:=mB) (mE:=(inferInstance : MeasurableSpace State))
      (P:=P) (L:=L) (Y:=Z) (F:=F) (t:=u.val) hL hz (now id u.val) (later id u.val)
      (before_cont u.val).measurable.comap_le (after_cont u.val).measurable.comap_le ?_ ?_
    · unfold now
      rw [comap_comp]
      exact hp _
    · unfold later
      rw [comap_comp]
      exact hi _
  exact (ae_all_iff.mpr step).mono fun _ h => factors_all h

def fibreLaw (Z : Ω → State) (L : Ω → B) (P : Measure Ω) [IsProbabilityMeasure P]
    (b : B) : ProbabilityMeasure State := ⟨condDistrib Z L P b,inferInstance⟩

abbrev filtration (ν : ProbabilityMeasure State) :=
  usual (sampleLaw ν) (current (sample_meas ν))

theorem conditional_realization (hL : Measurable[F 0] L) (hz : Measurable Z)
    (hp : ∀ t, now Z t ≤ F t) (hi : ∀ t, Indep (F t) (later Z t) P) :
    ∀ᵐ b ∂P.map L, RawRealization (sampleLaw (fibreLaw Z L P b))
      (filtration (fibreLaw Z L P b)) (sampleState (fibreLaw Z L P b)) := by
  filter_upwards [conditional_factors hL hz hp hi] with b hb
  exact realize (sample_meas _) (sample_factors hb)

omit [Nonempty State] in
theorem past [F.IsComplete P] {v : Paths.Field Ω} (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (Prod.fst ∘ Z) v)
    (ha : ∀ i (c : Node), 2 ≤ c.1 → Measurable[F (stop i c)] (fun ω => (Z ω).2 (address i c)))
    (t : ℝ≥0) : now Z t ≤ F t := by
  apply Measurable.comap_le
  apply Measurable.prodMk
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ start i c ≤ t
    · simp only [pastField,ite_eq_left h]
      exact (field_known hv hr h.1 i).mono (F.mono h.2) le_rfl
    simp only [pastField,ite_eq_right h]
    exact measurable_const
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ stop i c ≤ t
    · simp only [pastRaw,ite_eq_left h]
      exact (ha i c h.1).mono (F.mono h.2) le_rfl
    simp only [pastRaw,ite_eq_right h]
    exact measurable_const

end SHEUnified.Group11.Fibre
