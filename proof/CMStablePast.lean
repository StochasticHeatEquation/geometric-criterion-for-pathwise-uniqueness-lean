import CMStableFuture
import CellVersion

/-! The physical change at the completed joint input history. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}

open SHEClosed.Actual.Tight DotCM.Cells

@[instance_reducible] def markPast (t : ℝ≥0) : MeasurableSpace MarkedData :=
  (inferInstance : MeasurableSpace MarkedData) ⊓
    MeasurableSpace.map (fullArray D .all) (Couple.jumpPast D t)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem markPast_le (t : ℝ≥0) :
    markPast D t ≤ (inferInstance : MeasurableSpace MarkedData) := inf_le_left

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem counts_seen (t : ℝ≥0) :
    Measurable[Couple.jumpPast D t] (fun ω => oldMarks t (D.N ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  let A (n : ℕ) : Window a :=
    ⟨(S ∩ seen t) ∩ spanningSets (intensity a) n,
      (hs.inter (seen_meas t)).inter (measurableSet_spanningSets _ _),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
  have hm (n : ℕ) : Measurable[Couple.jumpPast D t] (fun ω => D.N ω (A n).carrier) := by
    have hx := (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
      (Couple.jumpPast_count D t (A n) (fun _ h => h.1.2))
    exact Group17.StableArray.meas_congr (P:=P) le_sup_right hx (by filter_upwards [D.version (A n)] with ω h using h.symm)
  have mono : Monotone fun n => (A n).carrier :=
    fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets _ h)
  convert Measurable.iSup hm using 1
  funext ω
  have e : (⋃ n, (A n).carrier) = S ∩ seen t := by
    simp only [A,← inter_iUnion,iUnion_spanningSets,inter_univ]
  rw [← mono.measure_iUnion,e,oldMarks,Measure.restrict_apply hs]
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem past_bound (t : ℝ≥0) : Couple.jumpPast D t ≤ aug P
    (MeasurableSpace.comap (fun ω => oldMarks t (D.N ω)) inferInstance) := by
  let J := MeasurableSpace.comap (fun ω => oldMarks t (D.N ω)) inferInstance
  let : MeasurableSpace Ω := m
  have null : nulls P ≤ aug P J := by
    apply MeasurableSpace.generateFrom_le
    intro S hS
    refine ⟨∅,@MeasurableSet.empty _ J,?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (show P S = 0 from hS)] with w hw
      using iff_of_false hw (notMem_empty _)
  refine sup_le (iSup_le fun A => ?_) null
  have mo : Measurable[J] (fun ω => oldMarks t (D.N ω)) := Measurable.of_comap_le le_rfl
  have hm := ((Measure.measurable_coe A.val.measurable).comp mo).mono (le_aug P J) le_rfl
  have e : (fun ω => oldMarks t (D.N ω) A.val.carrier) =ᵐ[P]
      (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A.val := by
    filter_upwards [D.version A.val] with ω h
    rw [oldMarks,Measure.restrict_apply A.val.measurable,inter_eq_self_of_subset_left
      (show A.val.carrier ⊆ {p : Point | p.1 ≤ t} from fun _ hp => A.property _ hp)]
    exact h
  have mh := Group17.StableArray.meas_congr (P:=P) null hm e
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
    Nat.cast_injective).measurable_comp_iff.mp mh |>.comap_le

theorem past_read {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableEq E] {t : ℝ≥0} {g : Measure Point → MarkedData}
    (mg : Measurable g) (hg : fullArray D .all =ᵐ[P] g ∘ D.N)
    {w : MarkedData → E} (mw : Measurable[markPast D t] w) :
    ∃ f : Measure Point → E, Measurable f ∧
      ∀ᵐ ν ∂P.map D.N, w (g ν) = f (oldMarks t ν) := by
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have h : Measurable[Couple.jumpPast D t] (w ∘ fullArray D .all) := fun _ h => (mw h).2
  obtain ⟨f,mf,he⟩ := standard_factor ((measurable_oldMarks t).comp mn)
    (h.mono (past_bound D t) le_rfl)
  refine ⟨f,mf,(ae_map_iff mn.aemeasurable (measurableSet_eq_fun
    ((mw.mono (markPast_le D t) le_rfl).comp mg) (mf.comp (measurable_oldMarks t)))).mpr ?_⟩
  filter_upwards [hg,he] with ω h1 h2
  exact (congrArg w h1.symm).trans h2

end DotCM.Gate
#check @DotCM.Gate.markPast_le
#print axioms DotCM.Gate.markPast_le
#check @DotCM.Gate.counts_seen
#print axioms DotCM.Gate.counts_seen
#check @DotCM.Gate.past_bound
#print axioms DotCM.Gate.past_bound
#check @DotCM.Gate.past_read
#print axioms DotCM.Gate.past_read
