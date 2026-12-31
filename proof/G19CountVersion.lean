import G19CountJoint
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

variable [F.IsComplete P] {S : Set Ω}

def scaledCount (D B : MarkedPRM a P F) (r s : Scalar Ω) (C : Window a) (w : Ω) :=
   ⌊(scaledSum D B r s w).real C.carrier⌋₊

theorem floor_meas : Measurable (fun x : ℝ => ⌊x⌋₊) :=
  (show Monotone (fun x : ℝ => ⌊x⌋₊) from fun _ _ h => Nat.floor_mono h).measurable

theorem count_meas (D B : MarkedPRM a P F) (un : UnitWeights F a.val r s) (C : Window a) :
    Measurable (scaledCount D B r s C) :=
  floor_meas.comp (scaled_meas D B un C.measurable).ennreal_toReal

theorem tally_restricted (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (V : ι → Window a) (S : Set Ω)
    (hc : S = univ ∨ ∃ t, MeasurableSet[F t] S ∧ ∀ i, ∀ q ∈ (V i).carrier, t < q.1) :
    (P.restrict S).map (tally (scaledSum D B r s) V) = (P.restrict S).map (tally D.N V) := by
  ext T hT
  have h1 := (sum_paid D B un).tally_meas V
  have h2 := (input_paid D).tally_meas V
  rw [Measure.map_apply h1 hT,Measure.map_apply h2 hT,Measure.restrict_apply (h1 hT),
    Measure.restrict_apply (h2 hT)]
  have he : hitLaw P S (tally (scaledSum D B r s) V) T = hitLaw P S (tally D.N V) T := by
    rcases hc with rfl | ⟨t,hS,hV⟩
    · exact full_law pair un V hT
    exact future_law pair un hV hS hT
  rw [hitLaw_eq P S h1 hT,hitLaw_eq P S h2 hT] at he
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    congrArg ENNReal.ofReal he

theorem count_version (pair : markedPair D B) (un : UnitWeights F a.val r s) (C : Window a) :
    ∀ᵐ w ∂P, scaledSum D B r s w C.carrier = (scaledCount D B r s C w : ℝ≥0∞) := by
  let V : Unit → Window a := fun _ => C
  have et := tally_restricted pair un V univ (.inl rfl)
  rw [Measure.restrict_univ] at et
  have hA : MeasurableSet {v : Counts Unit | (⌊v ()⌋₊ : ℝ) = v ()} :=
    measurableSet_eq_fun ((show Measurable (fun n : ℕ => (n:ℝ)) from .of_discrete).comp
      (floor_meas.comp (show Measurable (fun v : Counts Unit => v ()) from measurable_pi_apply ())))
      (measurable_pi_apply ())
  have e : ∀ᵐ v ∂P.map (tally D.N V), (⌊v ()⌋₊:ℝ) = v () := by
    apply (ae_map_iff ((input_paid D).tally_meas V).aemeasurable hA).mpr
    filter_upwards [D.version C] with w hw
    simp [tally,V,measureReal_def,hw]
  rw [←et] at e
  have e' := (ae_map_iff ((sum_paid D B un).tally_meas V).aemeasurable hA).mp e
  filter_upwards [e', (sum_paid D B un).finite C] with w hw hf
  change (scaledCount D B r s C w : ℝ) = (scaledSum D B r s w C.carrier).toReal at hw
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_toReal hf] using congrArg ENNReal.ofReal hw.symm

theorem count_profile_finite (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (V : ι → Window a) (S : Set Ω)
    (hc : S = univ ∨ ∃ t, MeasurableSet[F t] S ∧ ∀ i, ∀ q ∈ (V i).carrier, t < q.1) :
    (P.restrict S).map (profile (scaledCount D B r s) V) = (P.restrict S).map (profile D.count V) := by
  let f : Counts ι → ι → ℕ := fun x i => ⌊x i⌋₊
  have hf : Measurable f := Measurable.of_eval fun i => floor_meas.comp (measurable_pi_apply i)
  have e := congrArg (fun m : Measure (Counts ι) => m.map f) (tally_restricted pair un V S hc)
  rw [Measure.map_map hf ((sum_paid D B un).tally_meas V),
    Measure.map_map hf ((input_paid D).tally_meas V)] at e
  refine e.trans (Measure.map_congr (ae_restrict_of_ae ?_))
  filter_upwards [ae_all_iff.mpr fun i => D.version (V i)] with w hw
  funext i
  simp [Function.comp_apply,Shift.profile,f,tally,measureReal_def,hw i]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.scaledCount
#print axioms SHEUnified.Group19.Triangle.scaledCount
#check @SHEUnified.Group19.Triangle.floor_meas
#print axioms SHEUnified.Group19.Triangle.floor_meas
#check @SHEUnified.Group19.Triangle.count_meas
#print axioms SHEUnified.Group19.Triangle.count_meas
#check @SHEUnified.Group19.Triangle.tally_restricted
#print axioms SHEUnified.Group19.Triangle.tally_restricted
#check @SHEUnified.Group19.Triangle.count_version
#print axioms SHEUnified.Group19.Triangle.count_version
#check @SHEUnified.Group19.Triangle.count_profile_finite
#print axioms SHEUnified.Group19.Triangle.count_profile_finite

