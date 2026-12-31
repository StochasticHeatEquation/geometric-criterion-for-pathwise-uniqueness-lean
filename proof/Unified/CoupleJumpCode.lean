import Unified.CoupleJumpCodeBox

/-! Countably many actual PRM counts recover the full input modulo null
events. Finite boxes permit complements in the π-system argument. -/
open MeasureTheory MeasurableSpace Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)


def jumpCode (ω : Ω) (i : JumpIndex) : ℝ := D.count (jumpCell a i) ω

theorem measurable_jumpCode : Measurable (jumpCode D) :=
  measurable_pi_iff.mpr fun _i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (D.measurable _)

theorem jumpCode_le : MeasurableSpace.comap (jumpCode D) inferInstance ≤ jumpInput D := by
  apply measurable_iff_comap_le.mp
  have hc (i : JumpIndex) := jumpInput_count D (jumpCell a i)
  let := jumpInput D
  exact measurable_pi_iff.mpr fun _i =>
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hc _i)

namespace JumpBoxes
abbrev data := MeasurableSpace.comap (jumpCode D) inferInstance

omit [IsProbabilityMeasure P] in
private lemma aug_congr {Ω : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [MeasurableSpace E] {f g : Ω → E}
    (hf : Measurable[augment P H] f) (he : f =ᵐ[P] g) : Measurable[augment P H] g := by
  intro S hS
  obtain ⟨T,hT,ht⟩ := hf hS
  refine ⟨T,hT,?_⟩
  filter_upwards [ht,he] with ω hw hew
  simpa only [mem_preimage,hew] using hw

private lemma meas_cell (i : JumpIndex) :
    Measurable[augment P (data D)] (fun ω => D.N ω (jumpCell a i).carrier) := by
  have hcode : Measurable[data D] (jumpCode D) := Measurable.of_comap_le le_rfl
  have hc : Measurable[data D] (D.count (jumpCell a i)) :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).measurableEmbedding
      Nat.cast_injective).measurable_comp_iff.mp ((measurable_pi_apply i).comp hcode)
  have hu : data D ≤ augment P (data D) := fun S hs => ⟨S,hs,.refl _ _⟩
  exact aug_congr (((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hc).mono
    hu le_rfl) ((D.version (jumpCell a i)).mono fun _ h => h.symm)

private lemma full (a : Index) (n : ℕ) :
    (jumpCell a (n,n,n,n)).carrier = box n := by
  change box n ∩ embed ⁻¹' lower (n,n,n) = box n
  apply inter_eq_self_of_subset_left
  intro p hp
  change (p.1:ℝ) ≤ ((n:ℚ):ℝ) ∧ p.2.1 ≤ ((n:ℚ):ℝ) ∧ p.2.2 ≤ ((n:ℚ):ℝ)
  exact ⟨by exact_mod_cast hp.1.2,by exact_mod_cast hp.2.1.2,by exact_mod_cast hp.2.2.2⟩

private def localized (n : ℕ) (ω : Ω) : Measure Space := ((D.N ω).restrict (box n)).map embed

private lemma total (n : ℕ) (ω : Ω) : localized D n ω univ = D.N ω (box n) := by
  rw [localized,Measure.map_apply meas_embed .univ,preimage_univ,Measure.restrict_apply .univ,
    univ_inter]

lemma meas_localized (n : ℕ) (S : Set Space) (hS : MeasurableSet S) :
    Measurable[augment P (data D)] (fun ω => localized D n ω S) := by
  induction S,hS using MeasurableSpace.induction_on_inter gen_orthants pi_orthants with
  | empty => simp
  | basic S hS =>
    obtain ⟨T,hT,U,⟨V,hV,W,hW,rfl⟩,rfl⟩ := hS
    obtain ⟨t,ht⟩ := mem_iUnion.mp hT
    obtain ⟨x,hx⟩ := mem_iUnion.mp hV
    obtain ⟨z,hz⟩ := mem_iUnion.mp hW
    rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hx,mem_singleton_iff.mp hz]
    change Measurable[augment P (data D)] (fun ω => localized D n ω (lower (t,x,z)))
    simp only [localized,Measure.map_apply meas_embed (meas_lower _),
      Measure.restrict_apply (meas_embed (meas_lower _)),inter_comm _ (box n)]
    exact meas_cell D (n,t,x,z)
  | compl S hS ih =>
    have hu := meas_cell D (n,n,n,n)
    rw [full] at hu
    apply aug_congr (hu.sub ih)
    filter_upwards [D.version (jumpCell a (n,n,n,n))] with ω hw
    rw [full] at hw
    have hfin : IsFiniteMeasure (localized D n ω) :=
      ⟨by rw [total,hw]; exact ENNReal.natCast_lt_top _⟩
    rw [measure_compl hS (measure_ne_top _ _),total]
    rfl
  | iUnion s hd hm ih =>
    have hi (ω) := measure_iUnion (μ:=localized D n ω) hd hm
    simp_rw [hi]
    let := augment P (data D)
    exact Measurable.tsum ih


private lemma section_eval (n : ℕ) {S : Set Point} (hS : MeasurableSet S) :
    Measurable[augment P (data D)] (fun ω => D.N ω (S ∩ box n)) := by
  let back : Space → Point := fun z => (z.1.toNNReal,z.2)
  have hb : Measurable back := measurable_fst.real_toNNReal.prodMk measurable_snd
  have hh := meas_localized D n _ (hb hS)
  have he : embed ⁻¹' (back ⁻¹' S) = S := by
    ext p
    simp only [mem_preimage,embed,back,Real.toNNReal_coe,Prod.mk.eta]
  simp only [localized,Measure.map_apply meas_embed (hb hS),
    Measure.restrict_apply hS,he] at hh
  exact hh

theorem meas_eval {S : Set Point} (hS : MeasurableSet S) :
    Measurable[augment P (data D)] (fun ω => D.N ω S) := by
  have hm : Measurable[augment P (data D)] (fun ω => ⨆ n, D.N ω (S ∩ box n)) := by
    have hi := fun n => section_eval D n hS
    let := augment P (data D)
    exact Measurable.iSup hi
  apply aug_congr hm
  filter_upwards [cover D] with ω hw
  have hmono : Monotone (fun n => S ∩ box n) :=
    fun _ _ h => inter_subset_inter_right _ (mono_box h)
  rw [← hmono.measure_iUnion,← inter_iUnion]
  exact measure_congr (hw.mono fun p hp => and_iff_left hp)

theorem meas_count (A : Window a) :
    Measurable[augment P (data D)] (D.count A) := by
  have h := aug_congr (meas_eval D A.measurable)
    (show (fun ω => D.N ω A.carrier) =ᵐ[P] (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A from D.version A)
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
    Nat.cast_injective).measurable_comp_iff.mp h

end JumpBoxes
open JumpBoxes

theorem jumpInput_le_augment : jumpInput D ≤ augment P (data D) := by
  refine sup_le (iSup_le fun A => (meas_count D A).comap_le) (generateFrom_le ?_)
  intro S hS
  refine ⟨∅,@MeasurableSet.empty _ (data D),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with ω hw
  exact iff_of_false hw (notMem_empty _)

theorem jumpCode_complete (A : Set Ω) (hA : MeasurableSet[jumpInput D] A) :
    ∃ B : Set Ω, MeasurableSet[MeasurableSpace.comap (jumpCode D) inferInstance] B ∧
      A =ᵐ[P] B := jumpInput_le_augment D _ hA

end Unified.Couple
#print axioms Unified.Couple.measurable_jumpCode
#print axioms Unified.Couple.jumpCode_le
#print axioms Unified.Couple.jumpCode_complete
#print axioms Unified.Couple.jumpCell_carrier
