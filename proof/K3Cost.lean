import K3ClockDrift
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Theory05.Walsh
def strip (T : ℝ≥0) : Set XT := Prod.fst ⁻¹' Ioc 0 T

theorem strip_swap (T d : ℝ≥0) :
    (base 0 T).restrict (strip d) = (base 0 d).restrict (strip T) := by
  have e (r : ℝ≥0) : base 0 r = (time.prod volume).restrict (strip r) := by
    rw [base,zero_add,Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext p
    simp [strip]
  rw [e,e,strip,strip,Measure.restrict_restrict (measurable_fst measurableSet_Ioc),
    Measure.restrict_restrict (measurable_fst measurableSet_Ioc),inter_comm]

theorem cost_int {w : Ω} (hi : Integrable (src f d T H w) (Theory05.Walsh.slab T)) :
    Integrable (cost f d T H w) (base 0 d) ∧
      Real.sqrt 2 • (∫ z, src f d T H w z ∂Theory05.Walsh.slab T) =
        -(∫ z, cost f d T H w z ∂base 0 d) := by
  let e := Prod.map NNReal.toReal (id : ℝ → ℝ)
  have ms (t) : MeasurableSet (strip t) := measurable_fst measurableSet_Ioc
  have h (p : XT) :
      Real.sqrt 2 • src f d T H w (e p) = - (strip d).indicator (cost f d T H w) p := by
    rcases p with ⟨s,y⟩
    simp only [src,Theory05.Walsh.Shift.Vector.product,e,Prod.map_apply,id_eq,
      Real.toNNReal_coe,readAt,smul_smul]
    by_cases h : s ∈ Ioc 0 d
    · rw [indicator_of_mem (show (s,y) ∈ strip d from h),White.sign f h,neg_smul]
      rfl
    rw [indicator_of_notMem (show (s,y) ∉ strip d from h)]
    simp [White.control,kernel,timeWindow,h]
  have hx : (strip T).indicator (cost f d T H w) = cost f d T H w := by
    ext p
    by_cases hp : p.1 ∈ Ioc 0 T
    · exact indicator_of_mem (show p ∈ strip T from hp) _
    rw [indicator_of_notMem (show p ∉ strip T from hp)]
    simp [cost,Tail.window,hp]
  have he : (fun p => Real.sqrt 2 • (src f d T H w ∘ e) p) =
      fun p => -(strip d).indicator (cost f d T H w) p := funext h
  constructor
  · have ii := ((to_real T).integrable_comp_of_integrable hi).smul (Real.sqrt 2)
    change Integrable (fun p => Real.sqrt 2 • (src f d T H w ∘ e) p) (base 0 T) at ii
    rw [he] at ii
    change Integrable (-((strip d).indicator (cost f d T H w))) (base 0 T) at ii
    rw [integrable_neg_iff,integrable_indicator_iff (ms d),IntegrableOn,strip_swap] at ii
    rw [← hx,integrable_indicator_iff (ms T)]
    exact ii
  · have mp := (to_real T).map_eq
    rw [← mp, integral_map (to_real T).measurable.aemeasurable (by rw [mp]; exact hi.1),
      ← integral_smul]
    change (∫ p, Real.sqrt 2 • (src f d T H w ∘ e) p ∂base 0 T) = _
    rw [he,integral_neg,integral_indicator (ms d),strip_swap,← integral_indicator (ms T),hx]
#print axioms cost_int
end SHEUnified.K3.Cut