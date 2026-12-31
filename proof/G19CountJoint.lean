import G19Unlimited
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

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

variable {V : ι → Window a} {C : Window a} {T : Set (Counts ι)} {S : Set Ω} {t : ℝ≥0}

def recombine (x : Counts (ι → Prop)) : Counts ι :=
  fun i => ∑ b : {b : ι → Prop // b i}, x b.val

theorem recombine_meas : Measurable (recombine (ι:=ι)) := by
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_fun_sum _ fun b _ => measurable_pi_apply b.val

theorem tallied_atoms (p : Paid P F a M) (V : ι → Window a) :
    tally M V =ᵐ[P] recombine ∘ tally M (Shift.atom V) := by
  filter_upwards [ae_all_iff.mpr fun b => p.finite (Shift.atom V b)] with w h
  funext i
  have hu : (V i).carrier = ⋃ b : {b : ι → Prop // b i}, (Shift.atom V b.val).carrier := by
    ext q
    constructor
    · intro hq
      exact mem_iUnion.mpr ⟨⟨(fun j => q ∈ (V j).carrier),hq⟩,
        mem_iUnion.mpr ⟨i,hq⟩,mem_iInter.mpr fun _ => Iff.rfl⟩
    intro hq
    obtain ⟨b,hb⟩ := mem_iUnion.mp hq
    exact (show q ∈ (V i).carrier ↔ b.val i from mem_iInter.mp hb.2 i).mpr b.property
  change (M w).real (V i).carrier = _
  rw [hu,measureReal_iUnion_fintype (fun b c hne => atom_disjoint V (Subtype.val_injective.ne hne))
    (fun b => (Shift.atom V b.val).measurable) (fun b => h b.val)]
  rfl

theorem tally_project (p : Paid P F a M) (S : Set Ω) (V : ι → Window a) (T : Set (Counts ι)) :
    hitLaw P S (tally M V) T = hitLaw P S (tally M (Shift.atom V)) (recombine ⁻¹' T) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (tallied_atoms p V)] with w hw
  rw [hw]
  rfl

theorem future_law [F.IsComplete P] (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1)
    (hS : MeasurableSet[F t] S) (hT : MeasurableSet T) :
    hitLaw P S (tally (scaledSum D B r s) V) T = hitLaw P S (tally D.N V) T := by
  rw [tally_project (sum_paid D B un),tally_project (input_paid D)]
  refine disjoint_law pair un (atom_disjoint V) ?_ hS (recombine_meas hT)
  intro b q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq.1
  exact ht i q hi

theorem ignore_zero (p : Paid P F a M) (V : ι → Window a) :
    tally M V =ᵐ[P] tally M (later 0 ∘ V) := by
  have e (i) : intensity a (earlier 0 (V i)).carrier = 0 := by
    unfold earlier wcut
    dsimp only
    rw [inter_comm]
    exact clockMass_zero _ _
  have z (i) : ∀ᵐ w ∂P, M w (earlier 0 (V i)).carrier = 0 :=
    (lintegral_eq_zero_iff (p.eval _ (earlier 0 (V i)).measurable)).mp
      ((p.mean_all _).trans (e i))
  filter_upwards [cut_tally p V 0,ae_all_iff.mpr z] with w hw hz
  funext i
  rw [hw,Pi.add_apply,Pi.add_apply]
  change (M w (earlier 0 (V i)).carrier).toReal + _ = _
  rw [hz,ENNReal.toReal_zero,zero_add]

theorem full_law [F.IsComplete P] (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (V : ι → Window a) (hT : MeasurableSet T) :
    hitLaw P univ (tally (scaledSum D B r s) V) T = hitLaw P univ (tally D.N V) T := by
  have e {N : Ω → Measure Point} (p : Paid P F a N) :
      hitLaw P univ (tally N V) T = hitLaw P univ (tally N (later 0 ∘ V)) T :=
    integral_congr_ae (ae_restrict_of_ae ((ignore_zero p V).mono fun _ h => congrArg (flag T) h))
  rw [e (sum_paid D B un),e (input_paid D)]
  exact future_law pair un (t:=0) (fun _ _ h => h.2) MeasurableSet.univ hT

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.recombine
#print axioms SHEUnified.Group19.Triangle.recombine
#check @SHEUnified.Group19.Triangle.recombine_meas
#print axioms SHEUnified.Group19.Triangle.recombine_meas
#check @SHEUnified.Group19.Triangle.tallied_atoms
#print axioms SHEUnified.Group19.Triangle.tallied_atoms
#check @SHEUnified.Group19.Triangle.tally_project
#print axioms SHEUnified.Group19.Triangle.tally_project
#check @SHEUnified.Group19.Triangle.future_law
#print axioms SHEUnified.Group19.Triangle.future_law
#check @SHEUnified.Group19.Triangle.ignore_zero
#print axioms SHEUnified.Group19.Triangle.ignore_zero
#check @SHEUnified.Group19.Triangle.full_law
#print axioms SHEUnified.Group19.Triangle.full_law

