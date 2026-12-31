import G19OneArrival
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

variable {t : ℝ≥0} {Y : Ω → Counts ι} {T : Set (Counts ι)} {S : Set Ω}

def tally (M : Ω → Measure Point) (V : ι → Window a) (w : Ω) : Counts ι :=
  fun i => (M w).real (V i).carrier

theorem Paid.tally_meas (p : Paid P F a M) (V : ι → Window a) :
    Measurable (tally M V) :=
  Measurable.of_eval fun i => (p.eval _ (V i).measurable).ennreal_toReal

theorem flag_eq (Y : Ω → Counts ι) (T : Set (Counts ι)) :
    (fun w => flag T (Y w)) = (Y ⁻¹' T).indicator (fun _ => (1:ℝ)) := by
  funext w
  by_cases h : Y w ∈ T <;> simp [flag,h]

theorem flag_int (hY : Measurable Y) (hT : MeasurableSet T) (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun w => flag T (Y w)) P := by
  rw [flag_eq]
  exact (integrable_const _).indicator (hY hT)

theorem flag_cost (p : Paid P F a M) (C : Window a)
    (hY : Measurable Y) (hT : MeasurableSet T) :
    Integrable (fun w => (M w).real C.carrier * flag T (Y w)) P := by
  have e : (fun w => (M w).real C.carrier * flag T (Y w)) =
      (Y ⁻¹' T).indicator (fun w => (M w).real C.carrier) := by
    funext w
    by_cases h : Y w ∈ T <;> simp [flag,h]
  rw [e]
  exact (p.int C).indicator (hY hT)

theorem flag_payment (p : Paid P F a M) (C : Window a) (ht : ∀ q ∈ C.carrier, t < q.1)
    (hS : MeasurableSet[F t] S) (hY : Measurable[F t] Y) (hT : MeasurableSet T) :
    (∫ w in S, (M w).real C.carrier * flag T (Y w) ∂P) =
      (∫ w in S, flag T (Y w) ∂P) * (intensity a).real C.carrier := by
  have e : (fun w => (M w).real C.carrier * flag T (Y w)) =
      (Y ⁻¹' T).indicator (fun w => (M w).real C.carrier) := by
    funext w
    by_cases h : Y w ∈ T <;> simp [flag,h]
  have hm : MeasurableSet (Y ⁻¹' T) := F.le _ _ (hY hT)
  rw [e,flag_eq,integral_indicator hm,Measure.restrict_restrict hm,
    p.after C ((hY hT).inter hS) ht,integral_indicator_const _ hm,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def,measureReal_def,Measure.restrict_apply hm]

def shiftTest (T : Set (Counts ι)) (i : ι) := (fun x => x + oneHit i) ⁻¹' T

theorem shift_meas (hT : MeasurableSet T) (i : ι) : MeasurableSet (shiftTest T i) :=
  (measurable_id.add measurable_const) hT

theorem shift_flag (T : Set (Counts ι)) (i : ι) (x : Counts ι) :
    flag (shiftTest T i) x = flag T (x+oneHit i) := by
  by_cases h : x+oneHit i ∈ T <;> simp [flag,shiftTest,h]

def hitLaw (P : Measure Ω) (S : Set Ω) (Y : Ω → Counts ι) (T : Set (Counts ι)) :=
  ∫ w in S, flag T (Y w) ∂P

def evolveLaw (l : Set (Counts ι) → ℝ) (V : ι → Window a) (T : Set (Counts ι)) :=
  l T + ∑ i, (l (shiftTest T i) - l T) * (intensity a).real (V i).carrier

theorem step_payment (p : Paid P F a M) (V : ι → Window a)
    (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1) (hS : MeasurableSet[F t] S)
    (hY : Measurable[F t] Y) (hT : MeasurableSet T) :
    Integrable (fun w => stepTest T (Y w) (tally M V w)) P ∧
    (∫ w in S, stepTest T (Y w) (tally M V w) ∂P) = evolveLaw (hitLaw P S Y) V T := by
  have my := hY.mono (F.le t) le_rfl
  let f := fun i w => (M w).real (V i).carrier * flag (shiftTest T i) (Y w) -
    (M w).real (V i).carrier * flag T (Y w)
  have fi (i) : Integrable (f i) P :=
    (flag_cost p (V i) my (shift_meas hT i)).sub (flag_cost p (V i) my hT)
  have fs : Integrable (fun w => ∑ i, f i w) P := integrable_finsetSum _ fun i _ => fi i
  have ie := flag_int my hT P
  have eq : (fun w => stepTest T (Y w) (tally M V w)) =
      fun w => flag T (Y w) + ∑ i, f i w := by
    funext w
    simp only [stepTest,f,shift_flag,tally,mul_sub]
  rw [eq]
  refine ⟨ie.add fs,?_⟩
  rw [integral_add ie.integrableOn fs.integrableOn,integral_finsetSum _ (fun i _ => (fi i).integrableOn)]
  unfold evolveLaw hitLaw
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_sub (flag_cost p (V i) my (shift_meas hT i)).integrableOn
    (flag_cost p (V i) my hT).integrableOn,flag_payment p _ (ht i) hS hY (shift_meas hT i),
    flag_payment p _ (ht i) hS hY hT,sub_mul]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.tally
#print axioms SHEUnified.Group19.Triangle.tally
#check @SHEUnified.Group19.Triangle.Paid.tally_meas
#print axioms SHEUnified.Group19.Triangle.Paid.tally_meas
#check @SHEUnified.Group19.Triangle.flag_eq
#print axioms SHEUnified.Group19.Triangle.flag_eq
#check @SHEUnified.Group19.Triangle.flag_int
#print axioms SHEUnified.Group19.Triangle.flag_int
#check @SHEUnified.Group19.Triangle.flag_cost
#print axioms SHEUnified.Group19.Triangle.flag_cost
#check @SHEUnified.Group19.Triangle.flag_payment
#print axioms SHEUnified.Group19.Triangle.flag_payment
#check @SHEUnified.Group19.Triangle.shiftTest
#print axioms SHEUnified.Group19.Triangle.shiftTest
#check @SHEUnified.Group19.Triangle.shift_meas
#print axioms SHEUnified.Group19.Triangle.shift_meas
#check @SHEUnified.Group19.Triangle.shift_flag
#print axioms SHEUnified.Group19.Triangle.shift_flag
#check @SHEUnified.Group19.Triangle.hitLaw
#print axioms SHEUnified.Group19.Triangle.hitLaw
#check @SHEUnified.Group19.Triangle.evolveLaw
#print axioms SHEUnified.Group19.Triangle.evolveLaw
#check @SHEUnified.Group19.Triangle.step_payment
#print axioms SHEUnified.Group19.Triangle.step_payment

