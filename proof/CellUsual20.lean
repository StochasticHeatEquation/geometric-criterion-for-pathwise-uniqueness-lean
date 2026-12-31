import CellMarkExtension20
import Unified.PoissonJump
import Unified.PoissonUnit
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {α : Unified.Stable.Index}

/- Local copies with private namespace, identical definitions to
Unified.Theory10.Augmentation (augmented, usualPast) and Group06Retained
(ambient through usual_complete), to avoid requiring an unpublished import. -/
/-- Events admitting a representative in a given sigma field, modulo ambient null sets. -/
@[instance_reducible] def augmented (Q : Measure Ω) (f : MeasurableSpace Ω) :
    MeasurableSpace Ω where
  MeasurableSet' S := ∃ U, MeasurableSet[f] U ∧ S =ᵐ[Q] U
  measurableSet_empty := ⟨∅,MeasurableSet.empty,EventuallyEqSet.rfl⟩
  measurableSet_compl := by
    rintro S ⟨U,hu,he⟩
    refine ⟨Uᶜ,hu.compl,?_⟩
    filter_upwards [he] with ω h
    exact not_congr h
  measurableSet_iUnion := by
    intro S h
    choose U hu he using h
    refine ⟨⋃ n, U n, MeasurableSet.iUnion hu,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hw
    simp only [mem_iUnion]
    exact exists_congr hw

@[instance_reducible] def usualPast (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :=
  ⨅ s > r, augmented Q (F s)

/-- Same underlying points, completed ambient measurable space. -/
abbrev ambient (Q : Measure Ω) : MeasurableSpace Ω :=
  NullMeasurableSpace.instMeasurableSpace (μ := Q)

abbrev completedLaw (Q : Measure Ω) : Measure[ambient Q] Ω := Q.completion

def augmentedFiltration (F : Filtration ℝ≥0 m) (Q : Measure Ω) :
    Filtration ℝ≥0 (ambient Q) where
  seq t := augmented Q (F t)
  mono' := by
    rintro r s hrs S ⟨V,hV,he⟩
    exact ⟨V,F.mono hrs _ hV,he⟩
  le' := by
    rintro t S ⟨V,hV,he⟩
    have h : MeasurableSet V := F.le t _ hV
    exact (show NullMeasurableSet V Q from h.nullMeasurableSet).congr he.symm

abbrev usual (F : Filtration ℝ≥0 m) (Q : Measure Ω) : Filtration ℝ≥0 (ambient Q) :=
  (augmentedFiltration F Q).rightCont

theorem usual_eq (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :
    usual F Q r = usualPast F Q r :=
  Filtration.rightCont_eq (augmentedFiltration F Q) r

theorem original_le (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :
    F r ≤ usual F Q r := by
  intro S hs
  apply (augmentedFiltration F Q).le_rightCont r
  exact ⟨S,hs,EventuallyEqSet.rfl⟩

theorem usual_complete (F : Filtration ℝ≥0 m) (Q : Measure Ω) :
    (usual F Q).IsComplete (completedLaw Q) := by
  constructor
  intro S hS r
  apply (augmentedFiltration F Q).le_rightCont r
  refine ⟨∅,@MeasurableSet.empty Ω (F r),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (show Q S = 0 from hS)] with ω hw
  exact iff_of_false hw (notMem_empty _)


lemma completion_le (P : Measure Ω) : m ≤ ambient P := by
  intro S hS
  exact (show NullMeasurableSet S P from (show MeasurableSet S from hS).nullMeasurableSet)

instance completed_probability : IsProbabilityMeasure (completedLaw P) :=
  ⟨show P univ = 1 from measure_univ⟩

lemma future_anti (M : MarkedPRM α P F) : Antitone (futureCounts M.count) := by
  intro t u h
  apply iSup_le
  intro A
  exact le_iSup (fun B : {B : Window α // ∀ p ∈ B.carrier, t < p.1} =>
    MeasurableSpace.comap (M.count B.val) inferInstance)
    ⟨A.val,fun p hp => h.trans_lt (A.property p hp)⟩

theorem future_limit (M : MarkedPRM α P F) (t : ℝ≥0) {s : ℕ → ℝ≥0}
    (hs : StrictAnti s) (lim : Tendsto s atTop (𝓝[>] t)) :
    futureCounts M.count t ≤ augmented P (⨆ n, futureCounts M.count (s n)) := by
  let G := fun _ : Unit => ⨆ n, futureCounts M.count (s n)
  apply iSup_le
  rintro ⟨A,ha⟩
  let B : ℕ → Window α := fun n =>
    ⟨A.carrier ∩ {p : Point | s n < p.1},A.measurable.inter (measurableSet_lt measurable_const measurable_fst),
      ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩
  have mon : Monotone (fun n => (B n).carrier) := by
    intro i j hij p hp
    exact ⟨hp.1, (hs.antitone hij).trans_lt hp.2⟩
  have cover : (⋃ n, (B n).carrier) = A.carrier := by
    apply Set.Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro p hp
    obtain ⟨n,hn⟩ := (lim.mono_right nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds (ha p hp))).exists
    exact mem_iUnion.mpr ⟨n,hp,hn⟩
  let V := fun ω => ⨆ n, (M.count (B n) ω : ℝ≥0∞)
  have hv : Measurable[G ()] V := by
    apply Measurable.iSup (mδ := G ()) (f := fun n ω => (M.count (B n) ω : ℝ≥0∞))
    intro n
    have hb : Measurable[G ()] (M.count (B n)) := by
      apply Measurable.of_comap_le
      refine le_trans ?_ (le_iSup (fun j => futureCounts M.count (s j)) n)
      exact le_iSup (fun U : {U : Window α // ∀ p ∈ U.carrier, s n < p.1} =>
        MeasurableSpace.comap (M.count U.val) inferInstance)
        ⟨B n,fun _ h => h.2⟩
    exact (show Measurable (fun k : ℕ => (k:ℝ≥0∞)) from .of_discrete).comp hb
  have hvc : ∀ᵐ ω ∂P, (M.count A ω : ℝ≥0∞) = V ω := by
    filter_upwards [M.version A,ae_all_iff.mpr fun n => M.version (B n)] with ω h1 h2
    rw [← h1,← cover,mon.measure_iUnion]
    exact iSup_congr h2
  rintro _ ⟨U,hU,rfl⟩
  have hi : Function.Injective (fun k : ℕ => (k:ℝ≥0∞)) := Nat.cast_injective
  refine ⟨V ⁻¹' ((fun k : ℕ => (k:ℝ≥0∞)) '' U),hv (((Set.to_countable U).image _).measurableSet),?_⟩
  filter_upwards [hvc] with ω he
  change M.count A ω ∈ U ↔ V ω ∈ (fun k : ℕ => (k:ℝ≥0∞)) '' U
  rw [← he]
  exact (hi.mem_set_image).symm

theorem usual_future (M : MarkedPRM α P F) (t : ℝ≥0) :
    Indep (usual F P t) (futureCounts M.count t) (completedLaw P) := by
  obtain ⟨s,hs,hgt,lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin t
  let J := fun n => futureCounts M.count (s n)
  have hi (n : ℕ) : Indep (J n) (usual F P t) (completedLaw P) := by
    rw [Indep_iff]
    intro B A hb ha
    rw [usual_eq] at ha
    obtain ⟨T,hT,hAT⟩ := (show usualPast F P t ≤ augmented P (F (s n)) from
      iInf₂_le (s n) (hgt n)) _ ha
    change P (B ∩ A) = P B * P A
    have hab : B ∩ A =ᵐ[P] B ∩ T := by
      filter_upwards [hAT] with ω h
      exact and_congr_right fun _ => h
    rw [measure_congr hab,measure_congr hAT]
    exact (Indep_iff _ _ _).mp (M.future (s n)).symm B T hb hT
  have hh := indep_iSup_of_monotone hi
    (fun n => (future_counts_meas M (s n)).trans (completion_le P))
    ((usual F P).le t) (fun _ _ h => future_anti M (hs.antitone h))
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨U,hU,hBU⟩ := future_limit M t hs lim B hB
  change P (A ∩ B) = P A * P B
  have hab : A ∩ B =ᵐ[P] A ∩ U := by
    filter_upwards [hBU] with ω h
    exact and_congr_right fun _ => h
  rw [measure_congr hab,measure_congr hBU]
  exact (Indep_iff _ _ _).mp hh.symm A U hA hU

def usualPRM (M : MarkedPRM α P F) : MarkedPRM (m := ambient P) α (completedLaw P) (usual F P) := by
  have hi : Measurable[ambient P,m] id := (measurable_id' : Measurable[m,m] id).mono (completion_le P) le_rfl
  have hl : @Measure.map _ _ (ambient P) m id (completedLaw P) = P := by
    ext S hS
    rw [Measure.map_apply hi hS]
    rfl
  refine pullPRM (mΩ := ambient P) (mΞ := m) M hi hl (fun t => ?_) (fun t => ?_)
  · exact fun _ h => (original_le F P t) _ h
  · rw [MeasurableSpace.comap_id]
    exact usual_future M t

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
  {H : Filtration ℝ≥0 mΞ} {D : Finset ℤ} {Z : Ω → Cells D} {W : Ξ → Cells D}

/-- A marked realization of the *given* driver, with the original filtration
embedded and outer measures preserved even on nonmeasurable events. -/
structure Realizes (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (Z : Ω → Cells D) (C : ↥D → Set ℝ) (M : MarkedPRM α R H) (π : Ξ → Ω) : Prop where
  complete : H.IsComplete R
  right : H.IsRightContinuous
  measurable : Measurable π
  past : ∀ t, Measurable[H t,F t] π
  outer : ∀ A : Set Ω, R (π ⁻¹' A) = P A
  integral : ∀ i, Unified.Stable.IsIntegral M (fun _ => siteField (C i))
    (fun t ξ => Z (π ξ) i t)

/-- Transfer through an arbitrary measurable reference projection. The upper
bound for outer measures suffices in this direction. -/
theorem transfer_integral (M : MarkedPRM α R H) (N : MarkedPRM α P F)
    {ρ : Ω → Ξ} (mr : Measurable ρ) (law : P.map ρ = R)
    (hn : ∀ ω, N.N ω = M.N (ρ ω)) {z : Ω → Trace} {w : Ξ → Trace}
    (he : ∀ᵐ ω ∂P, z ω = w (ρ ω)) {h : Point → ℝ}
    (hi : Unified.Stable.IsIntegral M (fun _ => h) (fun t ξ => w ξ t)) :
    Unified.Stable.IsIntegral N (fun _ => h) (fun t ω => z ω t) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi T ε hε) (fun _ => bot_le) ?_
  intro n
  let B : Set Ξ := {ξ | ∃ t ≤ T, ε < |primitive α (M.N ξ) h n t - w ξ t|}
  refine le_trans (b := P (ρ ⁻¹' B)) ?_ ((show MeasurePreserving ρ P R from ⟨mr,law⟩).measure_preimage_le B)
  apply le_of_eq
  apply measure_congr
  filter_upwards [he] with ω ho
  simp only [B,mem_preimage,mem_ofPred_eq,hn,ho]

/-- Only the *reference* has a standard Borel sample space. There is no
regularity, atomlessness, auxiliary randomness or completeness requirement
on the original sample space. -/
theorem realization [StandardBorelSpace Ξ] [Nonempty Ξ]
    (hz : CellAdapted F Z) (hw : CellAdapted H W)
    (hlaw : P.map Z = R.map W) (hi : independentFuture P F Z)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsRightContinuous (Z ω i))
    (cw : ∀ᵐ ξ ∂R, ∀ i, IsRightContinuous (W ξ i))
    (M : MarkedPRM α R H) (C : ↥D → Set ℝ)
    (hwint : ∀ i, Unified.Stable.IsIntegral M (fun _ => siteField (C i)) (fun t ξ => W ξ i t)) :
    Realizes (mΞ := ambient (extend P R W hz.full)) P F Z C
      (usualPRM (markExtension hz hw hlaw hi M)) Prod.fst := by
  let Q := extend P R W hz.full
  let G := together F H
  have mp : Measurable[ambient Q,m] (Prod.fst : Ω × Ξ → Ω) :=
    measurable_fst.mono (completion_le Q) le_rfl
  have ms : Measurable[ambient Q,mΞ] (Prod.snd : Ω × Ξ → Ξ) :=
    measurable_snd.mono (completion_le Q) le_rfl
  have law : @Measure.map _ _ (ambient Q) mΞ Prod.snd (completedLaw Q) = R := by
    ext S hS
    rw [Measure.map_apply ms hS]
    exact (Measure.map_apply (μ := Q) measurable_snd hS).symm.trans
      (congrArg (fun r : Measure Ξ => r S) (coupled_snd hz.full hw.full hlaw))
  refine Realizes.mk (mΞ := ambient Q) (usual_complete G Q) ?_ mp (fun t => ?_)
    (fun A => outer_fst P (markKernel R W hz.full) A) (fun i => ?_)
  · exact (inferInstanceAs (usual G Q).IsRightContinuous)
  · exact (@measurable_fst Ω Ξ (F t) (H t)).mono (original_le G Q t) le_rfl
  · refine transfer_integral (m := ambient Q) (z := fun p => Z p.1 i)
      (w := fun ξ => W ξ i) M _ ms law (fun _ => rfl) ?_ (hwint i)
    have he := coupled_equal hz.full hw.full hlaw cz cw
    exact he.mono fun _ h => congrFun h i

#check usual_complete
#print axioms usual_complete
#check future_limit
#print axioms future_limit
#check usual_future
#print axioms usual_future
#check usualPRM
#print axioms usualPRM
#check transfer_integral
#print axioms transfer_integral
#check realization
#print axioms realization
end SHEUnified.G20Desc
end
