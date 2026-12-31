import Unified.DotTakeover.B31.HistoryMarked

/-! Two density records, exactly one noise grid. Independence at a cut concerns the
whole past of the pair. No separability of the initial history is used. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

abbrev Duo := State × Space

def second (z : Duo) : State := (z.2,z.1.2)
def raw (z : Duo) : ArrayR := z.1.2

theorem meas_second : Measurable second := measurable_snd.prodMk measurable_fst.snd
theorem meas_raw : Measurable raw := measurable_fst.snd

variable {Ω B : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {L : Ω → B} {Z : Ω → Duo}

@[instance_reducible] def now₂ (Z : Ω → Duo) (t : ℝ≥0) :=
  now (Prod.fst ∘ Z) t ⊔ now (second ∘ Z) t

def Factors₂ (P : Measure Ω) (Z : Ω → Duo) :=
  ∀ t, Indep (now₂ Z t) (later (Prod.fst ∘ Z) t) P

theorem now₂_mono (Z : Ω → Duo) : Monotone (now₂ Z) :=
  fun _ _ h => sup_le_sup (now_mono _ h) (now_mono _ h)

theorem now₂_le (hz : Measurable Z) (t : ℝ≥0) : now₂ Z t ≤ m :=
  sup_le ((before_cont t).measurable.comp hz.fst).comap_le
    ((before_cont t).measurable.comp (meas_second.comp hz)).comap_le

def both (t : ℝ≥0) (z : Duo) := (before t z.1,before t (second z))

theorem both_eq (Z : Ω → Duo) (t : ℝ≥0) :
    now₂ Z t = MeasurableSpace.comap (both t ∘ Z) inferInstance := by
  have ha : Measurable[now₂ Z t] (before t ∘ Prod.fst ∘ Z) :=
    Measurable.of_comap_le (show now (Prod.fst ∘ Z) t ≤ now₂ Z t from le_sup_left)
  have hb : Measurable[now₂ Z t] (before t ∘ second ∘ Z) :=
    Measurable.of_comap_le (show now (second ∘ Z) t ≤ now₂ Z t from le_sup_right)
  have h : Measurable[MeasurableSpace.comap (both t ∘ Z) inferInstance] (both t ∘ Z) :=
    Measurable.of_comap_le le_rfl
  exact le_antisymm (sup_le h.fst.comap_le h.snd.comap_le) (ha.prodMk hb).comap_le

theorem now_from_cuts_on (z : Ω → State) (t : ℝ≥0) :
    now z t ≤
      ⨆ u : ↥(cuts ∩ Iic t), now z u.val := by
  let G := ⨆ u : ↥(cuts ∩ Iic t), now z u.val
  have hm (u : ↥(cuts ∩ Iic t)) : Measurable[G] (before u.val ∘ z) :=
    Measurable.of_comap_le (le_iSup (fun r : ↥(cuts ∩ Iic t) => now z r.val) u)
  change MeasurableSpace.comap (before t ∘ z) _ ≤ G
  apply Measurable.comap_le
  apply Measurable.prodMk
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) G _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ start i c ≤ t
    · let u : ↥(cuts ∩ Iic t) :=
        ⟨start i c,Or.inr (Or.inl ⟨(i,c),rfl⟩),h.2⟩
      have hu : 2 ≤ c.1 ∧ start i c ≤ u.val := ⟨h.1,le_rfl⟩
      simpa only [Function.comp_def,before,pastField,ite_eq_left h,ite_eq_left hu] using
        (measurable_pi_apply (i,c)).comp (hm u).fst
    simp only [pastField,ite_eq_right h]
    exact measurable_const
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) G _
    rintro ⟨i,c⟩
    by_cases h : 2 ≤ c.1 ∧ stop i c ≤ t
    · let u : ↥(cuts ∩ Iic t) :=
        ⟨stop i c,Or.inr (Or.inr ⟨(i,c),rfl⟩),h.2⟩
      have hu : 2 ≤ c.1 ∧ stop i c ≤ u.val := ⟨h.1,le_rfl⟩
      simpa only [Function.comp_def,before,pastRaw,ite_eq_left h,ite_eq_left hu] using
        (measurable_pi_apply (i,c)).comp (hm u).snd
    simp only [pastRaw,ite_eq_right h]
    exact measurable_const

theorem both_from_cuts (Z : Ω → Duo) (t : ℝ≥0) :
    now₂ Z t ≤ ⨆ u : ↥(cuts ∩ Iic t), now₂ Z u.val :=
  sup_le ((now_from_cuts_on (Prod.fst ∘ Z) t).trans (iSup_mono fun _ => le_sup_left))
    ((now_from_cuts_on (second ∘ Z) t).trans (iSup_mono fun _ => le_sup_right))

theorem factors_all {Q : Measure Duo} [IsProbabilityMeasure Q]
    (h : ∀ u : ↥cuts, Indep (now₂ id u.val) (later Prod.fst u.val) Q) :
    Factors₂ Q id := by
  intro t
  letI : Nonempty ↥(cuts ∩ Iic t) :=
    ⟨⟨0,Or.inl rfl,Set.mem_Iic.mpr (by positivity : (0 : ℝ≥0) ≤ t)⟩⟩
  have hi (u : ↥(cuts ∩ Iic t)) : Indep (now₂ id u.val) (later Prod.fst t) Q :=
    indep_of_indep_of_le (h ⟨u.val,u.property.1⟩) le_rfl (later_anti Prod.fst u.property.2)
  have hb (u : ↥(cuts ∩ Iic t)) : now₂ id u.val ≤ (inferInstance : MeasurableSpace Duo) :=
    now₂_le measurable_id u.val
  have hd : later Prod.fst t ≤ (inferInstance : MeasurableSpace Duo) :=
    ((after_cont t).measurable.comp measurable_fst).comap_le
  have hm : Monotone (fun u : ↥(cuts ∩ Iic t) => now₂ (id : Duo → Duo) u.val) :=
    fun _ _ hu => now₂_mono id hu
  exact indep_of_indep_of_le (indep_iSup_of_monotone hi hb hd hm) (both_from_cuts id t) le_rfl


theorem conditional_factors₂ (hL : Measurable[F 0] L) (hz : Measurable Z)
    (hp : ∀ t, now₂ Z t ≤ F t) (hi : ∀ t, Indep (F t) (later (Prod.fst ∘ Z) t) P) :
    ∀ᵐ b ∂P.map L, Factors₂ (condDistrib Z L P b) id := by
  letI : Countable ↥cuts := cuts_count.to_subtype
  have step (u : ↥cuts) : ∀ᵐ b ∂P.map L,
      Indep (now₂ id u.val) (later Prod.fst u.val) (condDistrib Z L P b) := by
    haveI : @CountablyGenerated Duo (now₂ id u.val) := by
      rw [both_eq]
      exact CountablyGenerated.comap (both u.val ∘ id)
    haveI : @CountablyGenerated Duo (later Prod.fst u.val) :=
      CountablyGenerated.comap (afterCut u.val ∘ Prod.fst)
    refine cut (m:=m) (mB:=mB) (mE:=(inferInstance : MeasurableSpace Duo))
      (P:=P) (L:=L) (Y:=Z) (F:=F) (t:=u.val) hL hz (now₂ id u.val) (later Prod.fst u.val)
      (now₂_le measurable_id _) ((after_cont u.val).measurable.comp measurable_fst).comap_le ?_ ?_
    · rw [both_eq,MeasurableSpace.comap_comp]
      have hh := hp u.val
      rw [both_eq] at hh
      exact hh
    · unfold later
      rw [MeasurableSpace.comap_comp]
      exact hi _
  exact (ae_all_iff.mpr step).mono fun _ h => factors_all h

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.both_eq
#print axioms SHEUnified.Group11.Fibre.DF5.both_eq
#check @SHEUnified.Group11.Fibre.DF5.both_from_cuts
#print axioms SHEUnified.Group11.Fibre.DF5.both_from_cuts
#check @SHEUnified.Group11.Fibre.DF5.factors_all
#print axioms SHEUnified.Group11.Fibre.DF5.factors_all
#check @SHEUnified.Group11.Fibre.DF5.conditional_factors₂
#print axioms SHEUnified.Group11.Fibre.DF5.conditional_factors₂
