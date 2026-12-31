import Unified.Theory14.Localized
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {Ω ι J : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem sum_poisson {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (law : ∀ i, P.map (X i) = poissonMeasure (r i)) (s : Finset ι) :
    HasLaw (∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, r i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨(measurable_const (a := (0 : ℕ))).aemeasurable,?_⟩
    apply Measure.ext_of_singleton
    intro n
    change P.map (fun _ => (0 : ℕ)) {n} = _
    rw [poissonMeasure_singleton,Measure.map_apply (measurable_const (a := (0 : ℕ)))
      (measurableSet_singleton n)]
    cases n <;> simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (hi.indepFun_finsetSum_of_notMem hm h).symm.hasLaw_add_poissonMeasure
      ⟨(hm i).aemeasurable,law i⟩ ih

variable [Fintype ι] [Fintype J]

theorem prob_vector {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ι → Ω → X} (hm : ∀ i, Measurable (f i)) (hi : iIndepFun f P) (z : ι → X) :
    P {ω | (fun i => f i ω) = z} = ∏ i, P.map (f i) {z i} := by
  have : ∀ i, IsProbabilityMeasure (P.map (f i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  change P ((fun ω i => f i ω) ⁻¹' {z}) = _
  rw [← Measure.map_apply (measurable_pi_iff.mpr hm : Measurable fun ω i => f i ω)
    (measurableSet_singleton z),hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
    Measure.pi_singleton]

/-- Independence across sites and within each row implies independence
of complete column vectors. Factoring a matrix atom in both orders is
valid even for an empty index set. -/
theorem columns (X : ι → J → Ω → ℕ) (hm : ∀ i j, Measurable (X i j))
    (rows : iIndepFun (fun i ω j => X i j ω) P)
    (inside : ∀ i, iIndepFun (X i) P) :
    iIndepFun (fun j ω i => X i j ω) P := by
  let F (j : J) (ω : Ω) (i : ι) := X i j ω
  have mf (j : J) : Measurable (F j) := measurable_pi_iff.mpr fun i => hm i j
  have mr (i : ι) : Measurable (fun ω j => X i j ω) := measurable_pi_iff.mpr (hm i)
  have ci (j : J) : iIndepFun (fun i => X i j) P :=
    rows.comp (fun _ g => g j) (fun _ => measurable_pi_apply _)
  have : ∀ j, IsProbabilityMeasure (P.map (F j)) :=
    fun j => (Measure.isProbabilityMeasure_map_iff (mf j).aemeasurable).mpr inferInstance
  change iIndepFun F P
  apply (iIndepFun_iff_map_fun_eq_pi_map fun j => (mf j).aemeasurable).mpr
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_pi_iff.mpr mf : Measurable fun ω j => F j ω)
    (measurableSet_singleton z), Measure.pi_singleton]
  have eq : (fun ω j => F j ω) ⁻¹' {z} =
      {ω | (fun i j => X i j ω) = (fun i j => z j i)} := by
    ext ω
    change (fun j i => X i j ω) = z ↔ _
    exact ⟨fun h => funext fun i => funext fun j => congrFun (congrFun h j) i,
      fun h => funext fun j => funext fun i => congrFun (congrFun h i) j⟩
  rw [eq,prob_vector mr rows]
  have er (i : ι) : P.map (fun ω j => X i j ω) {fun j => z j i} =
      ∏ j, P.map (X i j) {z j i} := by
    rw [Measure.map_apply (mr i) (measurableSet_singleton _)]
    exact prob_vector (hm i) (inside i) _
  have ec (j : J) : P.map (F j) {z j} = ∏ i, P.map (X i j) {z j i} := by
    rw [Measure.map_apply (mf j) (measurableSet_singleton _)]
    exact prob_vector (fun i => hm i j) (ci j) _
  simp_rw [er,ec]
  exact Finset.prod_comm

end Unified.Theory14.Dual
