import SHEUnified.R3.KilledWindows
import SHEUnified.R3.PathwisePiece

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {L : Model D} {N : ℤ → Ω → Measure Raw} {T : ℝ≥0} {ω : Ω}

/-- The successful upper simulation witnesses all the lower simulations
on the same candidate list, with no exceptional set depending on x. -/
theorem lower_piece (C : CommonDriver L P F N) (good : Good L T (positive (window T N)) ω)
    (b : ℕ) (x : Start D) (hx : Dominated b x) (j : ℕ)
    (upper : (T : WithTop ℝ≥0) <
      (killedFamily C b (constantStart D b) (constant_dominated D b)).τ T j ω) :
    Piece (killedFamily C b x hx) T j ω := by
  let G := Killed.drift L
  let R := Killed.level L (constantStart D b).val j
  let M := window T N
  let w := records L T M R ω
  let A := killedFamily C b x hx
  have hw : Ordered w := ordered_book L T (positive M) (cap L R) ω
  have safe : (T : WithTop ℝ≥0) < stop G R T M x.val ω :=
    crossing_below (L := L) (x := x.val) (y := (constantStart D b).val)
      (t := T) (R := R) hw hx upper
  have coords := safe_coordinates (f := x.val) R x.property good safe
  have ch := actual_changes G R (f := x.val) x.property good
  have fin : (arrivals L M (stop G R T M x.val) (pre G R T M x.val) ω).Finite := by
    apply w.finite_toSet.subset
    intro p hp
    exact (arrival_update G R (f := x.val) x.property good hp).1
  have init := killed_initial C b x hx T j ω
  exact ⟨safe,trace_on_record (A.chain T j) safe good.1 init coords ch fin,
    good.1,init,coords,ch,fin⟩

/-- A common driver with a complete observation filtration produces a
single family, simultaneous in both start and time. The construction
requires no pre-existing solution of the stochastic equation. -/
theorem killed_strong_family (C : CommonDriver L P F N) :
    ∃ V W : Start D → ChainField Ω, StrongFamily L P F N V W := by
  apply synchronize_starts C (killedFamily C) (killed_initial C) (killed_right C)
  filter_upwards [ae_all_iff.mpr fun n : ℕ => good_ae (C.axis n).toSite] with ω good n
  exact lower_piece C (good n)

/-- The observation filtration is the usual augmentation of the
canonical Poisson history. Its future is independent at every fixed time. -/
theorem canonical_killed_family (L : Model D) :
    let δ := endless L
    let P := Source.Lift.prob D δ
    let Y := Source.Lift.projection D δ
    let F := Source.Lift.usual P
      (Source.Lift.recorded (Source.Lift.projection_preserving D δ).measurable)
    let N := Source.Lift.driver Y
    P.IsComplete ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
      (∀ t, ProbabilityTheory.Indep (F t) (Source.Lift.later Y t) P) ∧
      CommonDriver L P F N ∧ ∃ V W, StrongFamily L P F N V W := by
  obtain ⟨hP,hF,hR,hI,C⟩ := canonical_common_driver L
  exact ⟨hP,hF,hR,hI,C,killed_strong_family C⟩

end SHEUnified.R3
