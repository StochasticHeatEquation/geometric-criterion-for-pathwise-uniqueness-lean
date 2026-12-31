import G19Bisect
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

def limited (C : Window a) (n : ℕ) := wcut C _ (grow a n).measurable

theorem eventually_limited {N : Measure Point} (u : AtLeastOne N)
    (h : N C.carrier ≠ ∞) : ∀ᶠ n in atTop, N (limited C n).carrier = N C.carrier := by
  haveI : IsFiniteMeasure (N.restrict C.carrier) := isFiniteMeasure_restrict.mpr h
  let J := fun n => C.carrier \ (grow a n).carrier
  have m (n) : MeasurableSet (J n) := C.measurable.diff (grow a n).measurable
  have lim : Tendsto (fun n => N.restrict C.carrier (J n)) atTop
      (𝓝 (N.restrict C.carrier ∅)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty m
    filter_upwards with q
    filter_upwards [grow_cover a q] with n hn
    exact iff_of_false (fun g => g.2 hn) (notMem_empty _)
  rw [measure_empty] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change N.restrict C.carrier (J n) < 1 at hn
  rw [Measure.restrict_apply (m n),inter_eq_self_of_subset_left (show J n ⊆ C.carrier from diff_subset)] at hn
  have z : N (J n) = 0 := by_contra fun h' => hn.not_ge (u _ h')
  have e := measure_inter_add_diff (μ:=N) C.carrier (grow a n).measurable
  rw [show N (C.carrier \ (grow a n).carrier) = 0 from z,add_zero] at e
  exact e

theorem limited_law (p : Paid P F a M) (V : ι → Window a) (S : Set Ω)
    (hT : MeasurableSet T) :
    Tendsto (fun n => hitLaw P S (tally M (fun i => limited (V i) n)) T) atTop
      (𝓝 (hitLaw P S (tally M V) T)) := by
  unfold hitLaw
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun _ => (flag_int (p.tally_meas _) hT _).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with w
    unfold flag
    by_cases h : tally M (fun i => limited (V i) n) w ∈ T <;> simp [h]
  apply ae_restrict_of_ae
  filter_upwards [p.unit,ae_all_iff.mpr fun i => p.finite (V i)] with w hw hv
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr fun i => eventually_limited hw (hv i)] with n hn
  exact congrArg (flag T) (funext fun i => congrArg ENNReal.toReal (hn i).symm)

theorem disjoint_law [F.IsComplete P] (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (hd : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1)
    (hS : MeasurableSet[F t] S) (hT : MeasurableSet T) :
    hitLaw P S (tally (scaledSum D B r s) V) T = hitLaw P S (tally D.N V) T :=
  tendsto_nhds_unique_of_eventuallyEq (limited_law (sum_paid D B un) V S hT)
    (limited_law (input_paid D) V S hT)
    (Eventually.of_forall fun n => guarded_law pair un (grow_guards un n hd)
      (fun i q hq => ht i q hq.1) hS hT)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.limited
#print axioms SHEUnified.Group19.Triangle.limited
#check @SHEUnified.Group19.Triangle.eventually_limited
#print axioms SHEUnified.Group19.Triangle.eventually_limited
#check @SHEUnified.Group19.Triangle.limited_law
#print axioms SHEUnified.Group19.Triangle.limited_law
#check @SHEUnified.Group19.Triangle.disjoint_law
#print axioms SHEUnified.Group19.Triangle.disjoint_law

