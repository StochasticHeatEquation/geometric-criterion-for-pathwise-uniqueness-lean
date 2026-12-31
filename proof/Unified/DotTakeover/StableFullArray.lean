import Unified.DotTakeover.StableArrayReconstruction

open MeasureTheory MeasurableSpace Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Group17.StableArray
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

/-- Bounded, nonempty rational time-space rectangles on a prescribed side. -/
abbrev QBox := (ℚ × ℚ) × (ℚ × ℚ)

def startQ (i : QBox) := (i.1.1:ℝ).toNNReal
def stopQ (i : QBox) := (i.1.2:ℝ).toNNReal
abbrev Sheet (c : Side) := {i : QBox // 0 ≤ i.1.1 ∧ i.1.1 < i.1.2 ∧
    i.2.1 < i.2.2 ∧ Ioc (startQ i) (stopQ i) ⊆ times c}

abbrev Data (c : Side) := (Sheet c → ℝ) × (Address c → ℝ)

def boxValue (s t : ℝ≥0) (x y : ℝ) : Ω → ℝ := (exists_box D s t x y).choose t

theorem boxValue_meas {c : Side} {s t : ℝ≥0} (hs : Ioc s t ⊆ times c) (x y : ℝ) :
    Measurable[evaluations D c] (boxValue D s t x y) :=
  compensated_box_meas D hs (x := x) (y := y) (I := (exists_box D s t x y).choose)
    (exists_box D s t x y).choose_spec t

def fullArray (c : Side) (ω : Ω) : Data c :=
  (fun i => boxValue D (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2 ω,countArray D c ω)

@[instance_reducible] def fullField (c : Side) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fullArray D c) inferInstance ⊔ nulls P

theorem fullArray_meas_eval (c : Side) : Measurable[evaluations D c] (fullArray D c) := by
  have hx (i : Sheet c) := boxValue_meas D i.2.2.2.2 i.1.2.1 i.1.2.2
  have hy := countArray_meas_eval D c
  let := evaluations D c
  exact (measurable_pi_iff.mpr hx).prodMk hy

theorem evaluations_eq_fullField (c : Side) : evaluations D c = fullField D c := by
  refine le_antisymm ?_ (sup_le (fullArray_meas_eval D c).comap_le le_sup_right)
  rw [evaluations_eq_arrayField D c]
  have hm : Measurable[fullField D c] (fullArray D c) := Measurable.of_comap_le le_sup_left
  exact sup_le (measurable_snd.comp hm).comap_le le_sup_right

theorem fullArray_meas [P.IsComplete] (c : Side) : Measurable (fullArray D c) := by
  apply (fullArray_meas_eval D c).mono _ le_rfl
  rw [evaluations_eq_arrayField D c]
  exact sup_le (countArray_meas D c).comap_le
    (generateFrom_le fun _ h => measurableSet_of_null (μ := P) h)

theorem fullArray_past [F.IsComplete P] (r : ℚ) (hr : 0 ≤ r) :
    Measurable[F (r:ℝ).toNNReal] (fullArray D (.past r)) :=
  (fullArray_meas_eval D _).mono (evaluations_past D r hr) le_rfl

/- The augmentation uses all ambient null events. An event in it therefore
has a representative in the uncompleted field even when that field itself
has no measurable null cover of the exceptional set. -/
omit [IsProbabilityMeasure P] in
private theorem representative {G : MeasurableSpace Ω} {S : Set Ω}
    (hS : MeasurableSet[G ⊔ @nulls Ω m P] S) :
    ∃ T, MeasurableSet[G] T ∧ S =ᵐ[P] T := by
  let A : MeasurableSpace Ω := {
    MeasurableSet' := fun s => ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t
    measurableSet_empty := ⟨∅,@MeasurableSet.empty _ G,.refl _ _⟩
    measurableSet_compl := by
      rintro s ⟨t,ht,he⟩
      refine ⟨tᶜ,ht.compl,?_⟩
      filter_upwards [he] with ω hw
      exact not_congr hw
    measurableSet_iUnion := by
      intro s h
      choose t ht he using h
      refine ⟨⋃ i, t i,MeasurableSet.iUnion ht,?_⟩
      filter_upwards [ae_all_iff.mpr he] with ω hw
      exact mem_iUnion.trans ((exists_congr hw).trans mem_iUnion.symm) }
  have ha : G ⊔ @nulls Ω m P ≤ A := by
    refine sup_le (fun s hs => ⟨s,hs,.refl _ _⟩) (generateFrom_le ?_)
    intro s hs
    refine ⟨∅,@MeasurableSet.empty _ G,?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with ω hw
    exact iff_of_false hw (notMem_empty _)
  exact ha S hS

theorem future_indep (r : ℚ) (hr : 0 ≤ r) :
    Indep (F (r:ℝ).toNNReal) (evaluations D (.future r)) P := by
  rw [evaluations_future D r hr,Indep_iff]
  intro A B ha hb
  obtain ⟨T,ht,he⟩ := representative (P := P) hb
  rw [measure_congr (ae_eq_set_inter (show A =ᵐ[P] A from .refl _ _) he),measure_congr he]
  exact (Indep_iff _ _ _).mp (D.future _) _ _ ha ht

theorem past_future_indep [F.IsComplete P] (r : ℚ) (hr : 0 ≤ r) :
    Indep (fullField D (.past r)) (fullField D (.future r)) P := by
  rw [← evaluations_eq_fullField D,← evaluations_eq_fullField D]
  exact indep_of_indep_of_le (future_indep D r hr) (evaluations_past D r hr) le_rfl

omit [IsProbabilityMeasure P] in
private theorem data_factor {B : Type*} [MeasurableSpace B] {X : Ω → B}
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Y : Ω → E}
    (hy : Measurable[MeasurableSpace.comap X inferInstance ⊔ nulls P] Y) :
    ∃ g : B → E, Measurable g ∧ Y =ᵐ[P] g ∘ X := by
  classical
  obtain ⟨b,hb,hinj⟩ := measurable_injection_nat_bool_of_countablySeparated E
  let e := hb.measurableEmbedding hinj
  have hh (n : ℕ) : ∃ A : Set (B), MeasurableSet A ∧
      ∀ᵐ ω ∂P, b (Y ω) n = true ↔ X ω ∈ A := by
    have h : MeasurableSet[MeasurableSpace.comap X inferInstance ⊔ nulls P] {ω | b (Y ω) n = true} := by
      exact ((measurable_pi_apply n).comp (hb.comp hy)) (measurableSet_singleton true)
    obtain ⟨S,hS,he⟩ := representative (P := P) (G := MeasurableSpace.comap
      (X) inferInstance) h
    obtain ⟨A,ha,rfl⟩ := measurableSet_comap.mp hS
    exact ⟨A,ha,he⟩
  choose A hA h using hh
  let bits (x : B) (n : ℕ) := if x ∈ A n then true else false
  have hm : Measurable bits := measurable_pi_iff.mpr fun n =>
    Measurable.ite (hA n) measurable_const measurable_const
  refine ⟨e.invFun ∘ bits,e.measurable_invFun.comp hm,?_⟩
  filter_upwards [ae_all_iff.mpr h] with ω hw
  have he : bits (X ω) = b (Y ω) := by
    funext n
    by_cases hx : X ω ∈ A n
    · simp [bits,hx,(hw n).mpr hx]
    · simp [bits,hx,mt (hw n).mp hx]
  exact (e.leftInverse_invFun (Y ω)).symm.trans (congrArg e.invFun he.symm)

/-- A Borel function of the actual joint array, with a single exceptional
set for the entire output. In particular this applies to another real array. -/
theorem fullArray_factor {c : Side} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {Y : Ω → E} (hy : Measurable[evaluations D c] Y) :
    ∃ g : Data c → E, Measurable g ∧ Y =ᵐ[P] g ∘ fullArray D c := by
  rw [evaluations_eq_fullField D c] at hy
  exact data_factor (X := fullArray D c) (P := P) hy

theorem countArray_factor {c : Side} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {Y : Ω → E} (hy : Measurable[evaluations D c] Y) :
    ∃ g : (Address c → ℝ) → E, Measurable g ∧ Y =ᵐ[P] g ∘ countArray D c := by
  rw [evaluations_eq_arrayField D c] at hy
  exact data_factor (X := countArray D c) (P := P) hy

theorem recover_fullArray (c : Side) :
    ∃ g : (Address c → ℝ) → Data c, Measurable g ∧
      fullArray D c =ᵐ[P] g ∘ countArray D c :=
  countArray_factor D (fullArray_meas_eval D c)

/-- Translate rational test boxes, keeping the very same underlying N. -/
def shiftedRect (u : ℝ≥0) (l b : Q3) : Set Point :=
  (NNReal.toReal ⁻¹' Ioc ((u:ℝ) + (l.1:ℝ)) ((u:ℝ) + (b.1:ℝ))) ×ˢ
    Ioc (l.2.1:ℝ) (b.2.1:ℝ) ×ˢ Ioc (l.2.2:ℝ) (b.2.2:ℝ)

def shiftedWindow (a : Index) (u : ℝ≥0) (i : Address .all) : Window a where
  carrier := shiftedRect u i.1.1 i.1.2
  measurable := (NNReal.continuous_coe.measurable measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc)
  finite := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((u:ℝ) + (i.1.2.1:ℝ))
    apply ne_top_of_le_ne_top (rect_finite a i.1.1 (n,i.1.2.2) i.property.2.1)
    apply measure_mono
    intro p hp
    have hl : (i.1.1.1:ℝ) < p.1 := lt_of_le_of_lt
      (le_add_of_nonneg_left u.coe_nonneg) hp.1.1
    have ht : (p.1:ℝ) < n := lt_of_le_of_lt hp.1.2 hn
    exact ⟨⟨hl,by simpa using ht.le⟩,hp.2⟩

/-- An offset can be irrational. Both channels are evaluated directly on
the original driver over the translated test boxes. -/
def futureArray (u : ℝ≥0) (ω : Ω) : Data .all :=
  (fun i => boxValue D (u + startQ i.1) (u + stopQ i.1) i.1.2.1 i.1.2.2 ω,
   fun i => D.count (shiftedWindow a u i) ω)

theorem futureArray_meas_eval (u : ℝ≥0) {c : Side} (hu : Ioi u ⊆ times c) :
    Measurable[evaluations D c] (futureArray D u) := by
  have hx (i : Sheet .all) := boxValue_meas D (c := c) (s := u + startQ i.1)
    (t := u + stopQ i.1) (fun _ hp => hu (lt_of_le_of_lt
      (le_add_of_nonneg_right (show 0 ≤ startQ i.1 from zero_le)) hp.1)) i.1.2.1 i.1.2.2
  have hy (i : Address .all) : Measurable[evaluations D c] (D.count (shiftedWindow a u i)) := by
    apply window_count
    intro p hp
    apply hu
    exact NNReal.coe_lt_coe.mp (lt_of_le_of_lt (le_add_of_nonneg_right
      (show 0 ≤ (i.1.1.1:ℝ) by exact_mod_cast i.property.1)) hp.1.1)
  let := evaluations D c
  exact (measurable_pi_iff.mpr hx).prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hy i))

theorem futureArray_factor (u : ℝ≥0) :
    ∃ g : Data .all → Data .all, Measurable g ∧
      futureArray D u =ᵐ[P] g ∘ fullArray D .all :=
  fullArray_factor D (c := .all) (futureArray_meas_eval D u (subset_univ _))

theorem futureArray_factor_side (r : ℚ) (hr : 0 ≤ r) :
    ∃ g : Data (.future r) → Data .all, Measurable g ∧
      futureArray D (r:ℝ).toNNReal =ᵐ[P] g ∘ fullArray D (.future r) := by
  apply fullArray_factor D
  apply futureArray_meas_eval
  intro t ht
  change (r:ℝ) < (t:ℝ)
  simpa only [Real.coe_toNNReal _ (show (0:ℝ) ≤ r by exact_mod_cast hr)]
    using NNReal.coe_lt_coe.mpr (show (r:ℝ).toNNReal < t from ht)

/-- The past or future subarray is a pointwise Borel projection. The choice
of count and integral versions is identical on every shared coordinate. -/
def includeAddress {c : Side} (i : Address c) : Address .all :=
  ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,i.2.2.2.2.2.1,
    fun _ h => ⟨mem_univ _,(i.2.2.2.2.2.2 h).2⟩⟩

def includeSheet {c : Side} (i : Sheet c) : Sheet .all :=
  ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1,subset_univ _⟩

def project (c : Side) (x : Data .all) : Data c :=
  (fun i => x.1 (includeSheet i),fun i => x.2 (includeAddress i))

theorem project_meas (c : Side) : Measurable (project c) :=
  (measurable_pi_iff.mpr fun i => (measurable_pi_apply (includeSheet i)).comp
    measurable_fst).prodMk (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (includeAddress i)).comp measurable_snd)

theorem project_fullArray (c : Side) :
    project c ∘ fullArray D .all = fullArray D c := rfl

omit [IsProbabilityMeasure P] in
theorem nulls_eq_subsets (P : Measure Ω) :
    nulls P = generateFrom {S : Set Ω | ∃ T : Set Ω, MeasurableSet T ∧ P T = 0 ∧ S ⊆ T} := by
  unfold nulls
  congr 1
  ext S
  exact ⟨fun h => ⟨toMeasurable P S,measurableSet_toMeasurable _ _,
    (measure_toMeasurable S).trans h,subset_toMeasurable _ _⟩,
    fun ⟨_,_,ht,hs⟩ => measure_mono_null hs ht⟩

theorem evaluations_le_ambient [F.IsComplete P] (c : Side) : evaluations D c ≤ m := by
  rw [evaluations_eq_arrayField D c]
  exact sup_le (countArray_meas D c).comap_le (generateFrom_le fun _ h =>
    F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) (μ := P) h 0))

theorem fullArray_meas_filtered [F.IsComplete P] (c : Side) :
    Measurable (fullArray D c) :=
  (fullArray_meas_eval D c).mono (evaluations_le_ambient D c) le_rfl

theorem futureArray_meas_filtered [F.IsComplete P] (u : ℝ≥0) :
    Measurable (futureArray D u) :=
  (futureArray_meas_eval D u (c := .all) (subset_univ _)).mono
    (evaluations_le_ambient D .all) le_rfl

theorem evaluations_set_iff (c : Side) (A : Set Ω) :
    MeasurableSet[evaluations D c] A ↔
    ∃ B : Set (Data c), MeasurableSet B ∧ A =ᵐ[P] fullArray D c ⁻¹' B := by
  constructor
  · intro ha
    rw [evaluations_eq_fullField D c] at ha
    obtain ⟨S,hS,he⟩ := representative (P := P)
      (G := MeasurableSpace.comap (fullArray D c) inferInstance) ha
    obtain ⟨B,hB,rfl⟩ := measurableSet_comap.mp hS
    exact ⟨B,hB,he⟩
  · rintro ⟨B,hB,he⟩
    rw [← symmDiff_symmDiff_cancel_left (fullArray D c ⁻¹' B) A]
    exact ((fullArray_meas_eval D c) hB).symmDiff (null_meas (m := m) (P := P)
      le_sup_right ((measure_symmDiff_eq_zero_iff (μ := P)).mpr he.symm))

end Group17.StableArray

#print axioms Group17.StableArray.evaluations_eq_fullField
#print axioms Group17.StableArray.fullArray_meas
#print axioms Group17.StableArray.fullArray_past
#print axioms Group17.StableArray.future_indep
#print axioms Group17.StableArray.past_future_indep
#print axioms Group17.StableArray.fullArray_factor
#print axioms Group17.StableArray.recover_fullArray
#print axioms Group17.StableArray.futureArray_factor
#print axioms Group17.StableArray.futureArray_factor_side
#print axioms Group17.StableArray.project_meas
#print axioms Group17.StableArray.project_fullArray

#print axioms Group17.StableArray.nulls_eq_subsets
#print axioms Group17.StableArray.fullArray_meas_filtered
#print axioms Group17.StableArray.futureArray_meas_filtered
#print axioms Group17.StableArray.evaluations_set_iff
