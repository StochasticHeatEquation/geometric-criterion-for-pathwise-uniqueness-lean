import Unified.MildShiftPRMJoint
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A past test and a retained future test, conditioning on past and omitted future voids. -/
theorem split_factor {f g : MeasurableSpace Ω} (hi : Indep f g P)
    {A B E S V : Set Ω} (hA : MeasurableSet[f] A) (hB : MeasurableSet[g] B)
    (hS : MeasurableSet[f] S) (hV : MeasurableSet[g] V)
    (hE : MeasurableSet[m] E) (he : E =ᵐ[P] A ∩ B)
    (hd : P (B ∩ V) = P B * P V) :
    (P[|E]) (S ∩ V) = (P[|E]) S * P V := by
  let : MeasurableSpace Ω := m
  have h := (Indep_iff _ _ _).mp hi
  have aux (U : Set Ω) : P (E ∩ U) = P ((A ∩ B) ∩ U) := by
    apply measure_congr
    filter_upwards [he] with ω hw
    exact and_congr_left fun _ => hw
  rw [cond_apply hE, cond_apply hE, aux, aux,
    show A ∩ B ∩ (S ∩ V) = A ∩ S ∩ (B ∩ V) by ext; simp; tauto,
    show A ∩ B ∩ S = A ∩ S ∩ B by ext; simp; tauto,
    h _ _ (hA.inter hS) (hB.inter hV), h _ _ (hA.inter hS) hB, hd]
  simp only [mul_assoc]

end Unified.Theory10
#print axioms Unified.Theory10.split_factor

namespace Unified.Theory10
open Unified.Stable Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {ι : Type*}

open Classical in
/-- Independence of a finite retained vector from one disjoint window.
The coordinates of the vector need not be disjoint from one another. -/
theorem finite_band [Fintype ι] (B : Window a) (A : ι → Window a)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier) :
    IndepFun (D.count B) (profile D.count A) P := by
  let W : Option (ι → Prop) → Window a := fun o => o.elim B (atom A)
  have hba (b : ι → Prop) : Disjoint B.carrier (atom A b).carrier := by
    refine disjoint_left.mpr fun p hp h => ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
    exact disjoint_left.mp (hd i) hp hi
  have hw : Pairwise (fun i j => Disjoint (W i).carrier (W j).carrier) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hba _
    · exact (hba _).symm
    · exact atom_disjoint A (fun h => hij (congrArg some h))
  let S : Set (Option (ι → Prop)) := {none}
  let T := Sᶜ
  have hi := (disjointCounts D W hw).indepFun_set S T disjoint_compl_right
    (fun i => D.measurable (W i))
  let u : S := ⟨none,rfl⟩
  let v : (ι → Prop) → T := fun b => ⟨some b, by simp [T,S]⟩
  have h1 : IndepFun (D.count B) (fun ω b => D.count (atom A b) ω) P :=
    hi.comp (measurable_pi_apply u)
      (show Measurable (fun x : T → ℕ => fun b => x (v b)) from
        measurable_pi_iff.mpr fun b => measurable_pi_apply (v b))
  exact (h1.comp measurable_id (show Measurable (recover (ι:=ι)) from .of_discrete)).congr
    EventuallyEq.rfl (recover_count D A).symm

/-- Extend the disjoint-window identity to arbitrary families by finite projections. -/
theorem band_factor (B : Window a) (A : ι → Window a)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier) (V : Set (ι → ℕ)) (hv : MeasurableSet V) :
    P ({ω | D.count B ω = 0} ∩ profile D.count A ⁻¹' V) =
      P {ω | D.count B ω = 0} * P (profile D.count A ⁻¹' V) := by
  let Z := D.count B ⁻¹' {0}
  let X := profile D.count A
  have hm : Measurable X := measurable_pi_iff.mpr fun i => D.measurable _
  have eq : (P.restrict Z).map X = P Z • P.map X := by
    apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
      (P.restrict Z).map (fun ω (j : J) => D.count (A j.val) ω))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) hm]
      rfl
    · intro J
      rw [Measure.map_smul _ (Finset.measurable_restrict J).aemeasurable, Measure.map_map (Finset.measurable_restrict J) hm]
      let Y := profile D.count (fun j : J => A j.val)
      have hy : Measurable Y := measurable_pi_iff.mpr fun _ => D.measurable _
      change P Z • P.map Y = (P.restrict Z).map Y
      ext U hu
      rw [smul_apply, smul_eq_mul, Measure.map_apply hy hu, Measure.map_apply hy hu,
        Measure.restrict_apply (hy hu), inter_comm]
      exact ((finite_band D B (fun j : J => A j.val) (fun j => hd j.val)).measure_inter_preimage_eq_mul
        {0} U (measurableSet_singleton _) hu).symm
  have h := congrArg (fun μ : Measure (ι → ℕ) => μ V) eq
  change (P.restrict Z).map X V = (P Z • P.map X) V at h
  rw [smul_apply, smul_eq_mul, Measure.map_apply hm hv, Measure.map_apply hm hv,
    Measure.restrict_apply (hm hv), inter_comm] at h
  exact h
end Unified.Theory10
#print axioms Unified.Theory10.finite_band
#print axioms Unified.Theory10.band_factor

namespace Unified.Theory10
open Unified.Stable Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {ι : Type*}

/-- The actual random measure, not a choice of count version. -/
def absent (B : Window a) : Set Ω := {ω | D.N ω B.carrier = 0}

theorem absent_meas (B : Window a) : MeasurableSet (absent D B) :=
  D.eval _ B.measurable (measurableSet_singleton 0)

theorem absent_prob (B : Window a) :
    P (absent D B) = ENNReal.ofReal (Real.exp (-(intensity a).real B.carrier)) := by
  rw [← D.void_probability B]
  apply measure_congr
  filter_upwards [D.version B] with ω h
  change (D.N ω B.carrier = 0) ↔ (D.count B ω = 0)
  simp [h]

theorem absent_pos (B : Window a) : 0 < P (absent D B) := by
  rw [absent_prob]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem future_count (r : ℝ≥0) (C : Window a) (hc : ∀ p ∈ C.carrier, r < p.1) :
    Measurable[futureCounts D.count r] (D.count C) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup (fun B : after a r => MeasurableSpace.comap (D.count B.val) inferInstance)
    ⟨C,hc⟩

/-- Full joint increment identity under removal of any finite-intensity window. -/
theorem retained (B : Window a) (r : ℝ≥0) (A : ι → Window a)
    (hf : ∀ i, ∀ p ∈ (A i).carrier, r < p.1)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier)
    {S : Set Ω} (hs : MeasurableSet[F r] S) {V : Set (ι → ℕ)} (hv : MeasurableSet V) :
    (P[|absent D B]) (S ∩ profile D.count A ⁻¹' V) =
      (P[|absent D B]) S * P (profile D.count A ⁻¹' V) := by
  let L := B.take {p | p.1 ≤ r} (measurable_fst measurableSet_Iic)
  let R := B.take {p | r < p.1} (measurable_fst measurableSet_Ioi)
  have hl : Measurable[F r] (D.count L) := D.past r L fun _ h => h.2
  have hr := future_count D r R (fun _ h => h.2)
  have hx : Measurable[futureCounts D.count r] (profile D.count A) := by
    have hc (i : ι) := future_count D r (A i) (hf i)
    let : MeasurableSpace Ω := futureCounts D.count r
    exact measurable_pi_iff.mpr hc
  refine split_factor (m := m) (D.future r) (hl (measurableSet_singleton 0))
    (hr (measurableSet_singleton 0)) hs (hx hv) (absent_meas D B) ?_
    (band_factor D R A (fun i => (hd i).mono_left inter_subset_left) V hv)
  have hu : B.carrier = L.carrier ∪ R.carrier := by
    ext p
    change p ∈ B.carrier ↔ (p ∈ B.carrier ∧ p.1 ≤ r) ∨ (p ∈ B.carrier ∧ r < p.1)
    exact ⟨fun h => (le_or_gt p.1 r).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have hdis : Disjoint L.carrier R.carrier :=
    disjoint_left.mpr fun p l u => (not_lt_of_ge (show p.1 ≤ r from l.2)) u.2
  filter_upwards [D.version L, D.version R] with ω h₁ h₂
  change (D.N ω B.carrier = 0) ↔ (D.count L ω = 0 ∧ D.count R ω = 0)
  rw [hu, measure_union hdis R.measurable, h₁, h₂]
  simp

theorem retained_map (B : Window a) (r : ℝ≥0) (A : ι → Window a)
    (hf : ∀ i, ∀ p ∈ (A i).carrier, r < p.1)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier) :
    (P[|absent D B]).map (profile D.count A) = P.map (profile D.count A) := by
  have hm : Measurable (profile D.count A) := measurable_pi_iff.mpr fun _ => D.measurable _
  ext V hv
  rw [Measure.map_apply hm hv, Measure.map_apply hm hv]
  have h := retained D B r A hf hd (S := univ) MeasurableSet.univ hv
  rw [univ_inter, cond_apply (absent_meas D B) P univ, inter_univ,
    ENNReal.inv_mul_cancel (absent_pos D B).ne' (measure_ne_top P _), one_mul] at h
  exact h

end Unified.Theory10
#print axioms Unified.Theory10.retained
#print axioms Unified.Theory10.retained_map
