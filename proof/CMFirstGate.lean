import Unified.Theory11.Mecke
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Use only count evaluations on the complete PRM record. All
parameter-dependent sections are read through bounded finite kernels.
No sigma-finiteness of an arbitrary input measure is postulated. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {U : Type*} [MeasurableSpace U]

def part {f : U → Measure Point} (hf : Measurable f) (n : ℕ) : Kernel U Point where
  toFun v := if f v B.carrier ≤ (n : ℝ≥0∞) then (f v).restrict B.carrier else 0
  measurable' := by
    apply Measurable.ite (measurableSet_le ((Measure.measurable_coe B.measurable).comp hf)
      measurable_const) _ measurable_const
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.restrict_apply hS]
    exact (Measure.measurable_coe (hS.inter B.measurable)).comp hf

instance part_finite {f : U → Measure Point} (hf : Measurable f) (n : ℕ) :
    IsFiniteKernel (part B hf n) := by
  refine ⟨n,by finiteness,fun v => ?_⟩
  change (if f v B.carrier ≤ (n : ℝ≥0∞) then (f v).restrict B.carrier else 0) univ ≤ _
  split
  · simpa using ‹f v B.carrier ≤ (n:ℝ≥0∞)›
  · simp

def read (ν : Measure Point) (S : Set Point) : ℝ≥0∞ :=
  if ν B.carrier = ∞ then 0 else ν (S ∩ B.carrier)

theorem read_meas {f : U → Measure Point} (hf : Measurable f) {E : Set (U × Point)}
    (hE : MeasurableSet E) : Measurable (fun v => read B (f v) (Prod.mk v ⁻¹' E)) := by
  have hm (n : ℕ) : Measurable (fun v => part B hf n v (Prod.mk v ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left hE
  convert Measurable.iSup hm using 1
  funext v
  symm
  unfold read
  have step (n : ℕ) : part B hf n v (Prod.mk v ⁻¹' E) =
      if f v B.carrier ≤ (n:ℝ≥0∞) then f v ((Prod.mk v ⁻¹' E) ∩ B.carrier) else 0 := by
    change (if f v B.carrier ≤ (n:ℝ≥0∞) then (f v).restrict B.carrier else 0) _ = _
    split
    · exact Measure.restrict_apply (measurable_prodMk_left hE)
    · rfl
  simp_rw [step]
  by_cases ht : f v B.carrier = ∞
  · simp [ht]
  rw [ite_eq_right ht]
  refine le_antisymm (iSup_le fun n => by split <;> simp) ?_
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  exact le_iSup_of_le n (by rw [ite_eq_left hn.le])

def through (p : Point) := {z ∈ B.carrier | z.1 ≤ p.1}

def first (p : Point) (ν : Measure Point) : Prop :=
  ν B.carrier ≠ ∞ ∧ p ∈ B.carrier ∧ ν (through B p) = 1 ∧ ν {p} = 1

theorem through_meas (p : Point) : MeasurableSet (through B p) :=
  B.measurable.inter (measurableSet_le measurable_fst measurable_const)

theorem first_meas : MeasurableSet {z : Point × Measure Point | first B z.1 z.2} := by
  let V := {z : (Point × Measure Point) × Point | z.2.1 ≤ z.1.1.1}
  let H := {z : (Point × Measure Point) × Point | z.2 = z.1.1}
  have mv : MeasurableSet V := measurableSet_le measurable_snd.fst measurable_fst.fst.fst
  have mh : MeasurableSet H := measurableSet_eq_fun measurable_snd measurable_fst.fst
  have me : MeasurableSet {z : Point × Measure Point | z.2 B.carrier ≠ ∞} :=
    (measurableSet_eq_fun ((Measure.measurable_coe B.measurable).comp measurable_snd)
      measurable_const).compl
  convert me.inter ((measurable_fst B.measurable).inter
    ((measurableSet_eq_fun (read_meas B measurable_snd mv) (measurable_const (a:=(1:ℝ≥0∞)))).inter
     (measurableSet_eq_fun (read_meas B measurable_snd mh) (measurable_const (a:=(1:ℝ≥0∞)))))) using 1
  ext z
  change first B z.1 z.2 ↔ z.2 B.carrier ≠ ∞ ∧ z.1 ∈ B.carrier ∧
    read B z.2 (Prod.mk z ⁻¹' V) = 1 ∧ read B z.2 (Prod.mk z ⁻¹' H) = 1
  unfold first
  refine and_congr_right fun ht => and_congr_right fun hp => ?_
  have hv : (Prod.mk z ⁻¹' V) ∩ B.carrier = through B z.1 := inter_comm _ _
  have hh : (Prod.mk z ⁻¹' H) ∩ B.carrier = {z.1} :=
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp)
  rw [read,read,ite_eq_right ht,ite_eq_right ht,hv,hh]

end DotCM.Gate
#check @DotCM.Gate.read_meas
#print axioms DotCM.Gate.read_meas
#check @DotCM.Gate.through_meas
#print axioms DotCM.Gate.through_meas
#check @DotCM.Gate.first_meas
#print axioms DotCM.Gate.first_meas
