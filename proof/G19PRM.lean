import G19CountVersion
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}


variable [F.IsComplete P] {ι : Type*}

theorem count_profile (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (V : ι → Window a) (S : Set Ω)
    (hc : S = univ ∨ ∃ t, MeasurableSet[F t] S ∧ ∀ i, ∀ q ∈ (V i).carrier, t < q.1) :
    (P.restrict S).map (Shift.profile (scaledCount D B r s) V) =
      (P.restrict S).map (Shift.profile D.count V) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    (P.restrict S).map (fun w (j : J) => D.count (V j.val) w))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (Shift.profile (scaledCount D B r s) V) from
        measurable_pi_iff.mpr fun _ => count_meas D B un _)]
    apply count_profile_finite pair un (fun j : J => V j.val) S
    rcases hc with hu | ⟨t,hS,hV⟩
    · exact .inl hu
    exact .inr ⟨t,hS,fun j => hV j.val⟩
  intro J
  rw [Measure.map_map (Finset.measurable_restrict J)
    (show Measurable (Shift.profile D.count V) from measurable_pi_iff.mpr fun _ => D.measurable _)]
  rfl

theorem count_events (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (V : ι → Window a) {T : Set (ι → ℕ)} (hT : MeasurableSet T) :
    P (Shift.profile (scaledCount D B r s) V ⁻¹' T) = P (Shift.profile D.count V ⁻¹' T) := by
  have e := count_profile pair un V univ (.inl rfl)
  rw [Measure.restrict_univ] at e
  exact (Measure.map_apply (show Measurable (Shift.profile (scaledCount D B r s) V) from
    measurable_pi_iff.mpr fun _ => count_meas D B un _) hT).symm.trans
      ((congrArg (fun m : Measure (ι → ℕ) => m T) e).trans
        (Measure.map_apply (measurable_pi_iff.mpr fun _ => D.measurable _) hT))

theorem count_map (pair : markedPair D B) (un : UnitWeights F a.val r s) (C : Window a) :
    P.map (scaledCount D B r s C) = P.map (D.count C) := by
  ext S hS
  rw [Measure.map_apply (count_meas D B un C) hS,Measure.map_apply (D.measurable C) hS]
  exact count_events pair un (fun _ : Unit => C) (measurable_pi_apply () hS)

theorem count_disjoint (pair : markedPair D B) (un : UnitWeights F a.val r s)
    {n : ℕ} (V : Fin n → Window a) (hd : Pairwise (fun i j => Disjoint (V i).carrier (V j).carrier)) :
    iIndepFun (fun i => scaledCount D B r s (V i)) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (count_meas D B un (V i)).aemeasurable)).mpr
  simp only [count_map pair un]
  rw [← (D.disjoint n V hd).map_fun_eq_pi_map (fun i => (D.measurable (V i)).aemeasurable)]
  have e := count_profile pair un V univ (.inl rfl)
  rw [Measure.restrict_univ] at e
  exact e

theorem count_future (pair : markedPair D B) (un : UnitWeights F a.val r s) (t : ℝ≥0) :
    Indep (F t) (futureCounts (scaledCount D B r s) t) P := by
  have ind := D.future t
  rw [future_profile,Indep_iff] at ind ⊢
  intro S U hS hU
  obtain ⟨T,hT,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  let V : Shift.after a t → Window a := fun i => i.val
  have he := count_profile pair un V S (.inr ⟨t,hS,fun i => i.property⟩)
  have h1 : Measurable (Shift.profile (scaledCount D B r s) V) :=
    measurable_pi_iff.mpr fun _ => count_meas D B un _
  have h2 : Measurable (Shift.profile D.count V) := measurable_pi_iff.mpr fun _ => D.measurable _
  have e : P (S ∩ Shift.profile (scaledCount D B r s) V ⁻¹' T) =
      P (S ∩ Shift.profile D.count V ⁻¹' T) := by
    rw [inter_comm S,inter_comm S,← Measure.restrict_apply (h1 hT),
      ← Measure.restrict_apply (h2 hT),← Measure.map_apply h1 hT,he,Measure.map_apply h2 hT]
  rw [count_events pair un _ hT]
  exact e.trans (ind _ _ hS (MeasurableSpace.measurableSet_comap.mpr ⟨T,hT,rfl⟩))

def actual_scaled_prm (pair : markedPair D B) (un : UnitWeights F a.val r s) :
    MarkedPRM a P F where
  N := scaledSum D B r s
  eval _ h := scaled_meas D B un h
  count := scaledCount D B r s
  measurable := count_meas D B un
  version := count_version pair un
  law C := (count_map pair un C).trans (D.law C)
  disjoint _ V hd := count_disjoint pair un V hd
  past t C h := floor_meas.comp (scaled_past D B un C.measurable t h).ennreal_toReal
  future := count_future pair un

theorem normalized_rescaling [F.IsRightContinuous] (pair : markedPair D B)
    (un : UnitWeights F a.val r s) :
    ∃ A : MarkedPRM a P F, A.N = scaledSum D B r s ∧ MarkedRescaling D B A r s :=
  ⟨actual_scaled_prm pair un,rfl,rescale_compensated un EventuallyEq.rfl⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.count_profile
#print axioms SHEUnified.Group19.Triangle.count_profile
#check @SHEUnified.Group19.Triangle.count_events
#print axioms SHEUnified.Group19.Triangle.count_events
#check @SHEUnified.Group19.Triangle.count_map
#print axioms SHEUnified.Group19.Triangle.count_map
#check @SHEUnified.Group19.Triangle.count_disjoint
#print axioms SHEUnified.Group19.Triangle.count_disjoint
#check @SHEUnified.Group19.Triangle.count_future
#print axioms SHEUnified.Group19.Triangle.count_future
#check @SHEUnified.Group19.Triangle.actual_scaled_prm
#print axioms SHEUnified.Group19.Triangle.actual_scaled_prm
#check @SHEUnified.Group19.Triangle.normalized_rescaling
#print axioms SHEUnified.Group19.Triangle.normalized_rescaling

