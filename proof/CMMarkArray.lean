import CMMarkUp
import Unified.DotTakeover.StableFullArray

/-! Real joint compensated/count arrays as functions of full records.
The inverse direction uses completed evaluations, allowing Borel
factorization on the prescribed driver law. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

def codes (a : Index) (ν : Measure Point) (i : Address .all) :=
  (ν (asWindow a i).carrier).toReal

theorem codes_meas (a : Index) : Measurable (codes a) :=
  measurable_pi_iff.mpr fun i => (Measure.measurable_coe (asWindow a i).measurable).ennreal_toReal

theorem codes_read : codes a ∘ D.N =ᵐ[P] countArray D .all := by
  filter_upwards [ae_all_iff.mpr (fun i : Address .all => D.version (asWindow a i))] with ω h
  funext i
  simp [codes,h,countArray]

theorem encode_joint :
    ∃ g : Measure Point → Data .all, Measurable g ∧
      fullArray D .all =ᵐ[P] g ∘ D.N := by
  obtain ⟨g,mg,hg⟩ := recover_fullArray D .all
  exact ⟨g ∘ codes a,mg.comp (codes_meas a),
    hg.trans ((codes_read D).symm.mono fun _ h => congrArg g h)⟩

theorem joint_record_meas : Measurable[evaluations D .all] D.N := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  have h := eval_meas D (hs.inter (region_meas .all)) inter_subset_right
  apply Group17.StableArray.meas_congr (P:=P) le_sup_right h
  filter_upwards [D.positive_marks] with ω hω
  exact measure_congr (hω.mono fun p hp => ⟨fun e => e.1,fun e => ⟨e,mem_univ _,mem_univ _,hp⟩⟩)

theorem array_event {S : Set (Measure Point)} (hs : MeasurableSet S) :
    ∃ T : Set (Data .all), MeasurableSet T ∧ D.N ⁻¹' S =ᵐ[P] fullArray D .all ⁻¹' T :=
  (evaluations_set_iff D .all _).mp (joint_record_meas D hs)

variable [F.IsComplete P]

omit [F.IsComplete P] in
theorem joint_law {g : Measure Point → Data .all} (mg : Measurable g)
    (hg : fullArray D .all =ᵐ[P] g ∘ D.N) :
    MeasurePreserving g (P.map D.N) (P.map (fullArray D .all)) := by
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  exact ⟨mg,(Measure.map_map mg mn).trans (Measure.map_congr hg.symm)⟩

def repair {U : Type*} (f : U → U) (u : U) := if f (f u) = u then f u else u

theorem repair_meas {U : Type*} [MeasurableSpace U] [MeasurableEq U]
    {f : U → U} (hf : Measurable f) : Measurable (repair f) :=
  Measurable.ite (measurableSet_eq_fun (hf.comp hf) measurable_id) hf measurable_id

theorem repair_involutive {U : Type*} (f : U → U) : Function.Involutive (repair f) := by
  intro u
  by_cases h : f (f u) = u
  · have e : repair f u = f u := ite_eq_left h
    rw [e,repair,ite_eq_left (congrArg f h),h]
  · have e : repair f u = u := ite_eq_right h
    rw [e,e]

theorem lift_symmetry {f0 : Measure Point → Measure Point}
    (hU : MeasurePreserving f0 (P.map D.N) (P.map D.N)) (h2U : Function.Involutive f0) {g : Measure Point → Data .all} (mg : Measurable g)
    (hg : fullArray D .all =ᵐ[P] g ∘ D.N) :
    ∃ T : Data .all → Data .all, Function.Involutive T ∧
      MeasurePreserving T (P.map (fullArray D .all)) (P.map (fullArray D .all)) ∧
      ∀ᵐ ν ∂P.map D.N, T (g ν) = g (f0 ν) := by
  let U := f0
  have hu := hU
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have hG := joint_law D mg hg
  obtain ⟨f,hf,he⟩ := fullArray_factor D
    ((mg.comp (hU.measurable)).comp (joint_record_meas D))
  have h1 : ∀ᵐ ν ∂P.map D.N, f (g ν) = g (U ν) := by
    apply (ae_map_iff mn.aemeasurable (measurableSet_eq_fun (hf.comp mg)
      (mg.comp hu.measurable))).mpr
    filter_upwards [hg,he] with ω hω h
    exact (congrArg f hω.symm).trans h.symm
  have h2 : ∀ᵐ ν ∂P.map D.N, repair f (g ν) = g (U ν) := by
    filter_upwards [h1,hu.quasiMeasurePreserving.ae h1] with ν h h'
    have e : f (f (g ν)) = g ν := by
      rw [h,h']
      exact congrArg g (h2U ν)
    rw [repair,ite_eq_left e,h]
  refine ⟨repair f,repair_involutive _,⟨repair_meas hf,?_⟩,h2⟩
  rw [← hG.map_eq,Measure.map_map (repair_meas hf) mg]
  exact (Measure.map_congr (show repair f ∘ g =ᵐ[P.map D.N] g ∘ U from h2)).trans
    ((hG.comp hu).map_eq.trans hG.map_eq.symm)

theorem array_involution (hc : 1 < c) {g : Measure Point → Data .all} (mg : Measurable g)
    (hg : fullArray D .all =ᵐ[P] g ∘ D.N) :
    ∃ T : Data .all → Data .all, Function.Involutive T ∧
      MeasurePreserving T (P.map (fullArray D .all)) (P.map (fullArray D .all)) ∧
      ∀ᵐ ν ∂P.map D.N, T (g ν) = g (edit a c hc ν) :=
  lift_symmetry D (edit_law a D hc) (edit_inverse a hc) mg hg

end DotCM.Gate
#check @DotCM.Gate.codes_meas
#print axioms DotCM.Gate.codes_meas
#check @DotCM.Gate.codes_read
#print axioms DotCM.Gate.codes_read
#check @DotCM.Gate.encode_joint
#print axioms DotCM.Gate.encode_joint
#check @DotCM.Gate.joint_record_meas
#print axioms DotCM.Gate.joint_record_meas
#check @DotCM.Gate.array_event
#print axioms DotCM.Gate.array_event
#check @DotCM.Gate.joint_law
#print axioms DotCM.Gate.joint_law
#check @DotCM.Gate.repair_meas
#print axioms DotCM.Gate.repair_meas
#check @DotCM.Gate.repair_involutive
#print axioms DotCM.Gate.repair_involutive
#check @DotCM.Gate.lift_symmetry
#print axioms DotCM.Gate.lift_symmetry
#check @DotCM.Gate.array_involution
#print axioms DotCM.Gate.array_involution
