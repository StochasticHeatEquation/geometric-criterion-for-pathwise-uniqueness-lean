import G19Payment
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

def arrivals (D B : MarkedPRM a P F) (C : Window a) (w : Ω) :=
  D.count C w + B.count C w

def overrun (D B : MarkedPRM a P F) (C : Window a) (w : Ω) : ℝ :=
  (arrivals D B C w : ℝ) - {z | arrivals D B C z ≠ 0}.indicator (fun _ => (1:ℝ)) w

theorem overrun_pos (D B : MarkedPRM a P F) (C : Window a) (w : Ω) : 0 ≤ overrun D B C w := by
  unfold overrun
  by_cases h : arrivals D B C w = 0
  · simp [h]
  rw [indicator_of_mem (show w ∈ {x | arrivals D B C x ≠ 0} from h)]
  exact sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem count_int [F.IsComplete P] (D : MarkedPRM a P F) (C : Window a) :
    Integrable (fun w => (D.count C w : ℝ)) P ∧
    (∫ w, (D.count C w : ℝ) ∂P) = (intensity a).real C.carrier := by
  have he : (fun w => (D.N w).real C.carrier) =ᵐ[P] fun w => (D.count C w : ℝ) := by
    filter_upwards [D.version C] with w hw
    simp [measureReal_def,hw]
  exact ⟨((input_paid D).int C).congr he,(integral_congr_ae he.symm).trans ((input_paid D).full C)⟩

theorem silent_prob (pair : markedPair D B) (C : Window a) :
    P.real {w | arrivals D B C w = 0} = Real.exp (-(2*(intensity a).real C.carrier)) := by
  have i : IndepFun (D.count C) (B.count C) P :=
    pair.2.1.comp (measurable_pi_apply C) (measurable_pi_apply C)
  have h := i.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton _) (measurableSet_singleton _)
  change P ({w | D.count C w = 0} ∩ {w | B.count C w = 0}) =
    P {w | D.count C w = 0} * P {w | B.count C w = 0} at h
  rw [measureReal_def,show {w | arrivals D B C w = 0} =
    {w | D.count C w = 0} ∩ {w | B.count C w = 0} by ext; simp [arrivals],
    h,D.void_probability,B.void_probability,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,← Real.exp_add,two_mul,neg_add]

theorem overrun_bound [F.IsComplete P] (pair : markedPair D B) (C : Window a) :
    Integrable (overrun D B C) P ∧
    (∫ w, overrun D B C w ∂P) ≤ 4*((intensity a).real C.carrier)^2 := by
  let E := {w | arrivals D B C w = 0}
  have mE : MeasurableSet E := ((D.measurable C).add (B.measurable C)) (measurableSet_singleton 0)
  have hE : Integrable (Eᶜ.indicator (fun _ => (1:ℝ))) P :=
    (integrable_const _).indicator mE.compl
  obtain ⟨d,hd⟩ := count_int D C
  obtain ⟨b,hb⟩ := count_int B C
  have e : overrun D B C = fun w => (D.count C w : ℝ) + (B.count C w : ℝ) -
      Eᶜ.indicator (fun _ => (1:ℝ)) w := by
    funext w
    simp only [overrun,arrivals,Nat.cast_add]
    rfl
  rw [e]
  refine ⟨(d.add b).sub hE,?_⟩
  rw [integral_sub (show Integrable (fun w => (D.count C w : ℝ) + (B.count C w : ℝ)) P from d.add b) hE,integral_add d b,hd,hb,integral_indicator_const _ mE.compl,
    smul_eq_mul,mul_one,measureReal_compl mE,probReal_univ]
  have hE' : P.real E = _ := silent_prob pair C
  rw [hE']
  let x := (intensity a).real C.carrier
  have hx : 0 ≤ x := measureReal_nonneg
  have hh : Real.exp (-(2*x)) ≤ (2*x+1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp (2*x))
  change x+x-(1-Real.exp (-(2*x))) ≤ 4*x^2
  refine le_trans (show x+x-(1-Real.exp (-(2*x))) ≤ x+x-(1-(2*x+1)⁻¹) by linarith) ?_
  field_simp
  nlinarith [pow_nonneg hx 3]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.arrivals
#print axioms SHEUnified.Group19.Triangle.arrivals
#check @SHEUnified.Group19.Triangle.overrun
#print axioms SHEUnified.Group19.Triangle.overrun
#check @SHEUnified.Group19.Triangle.overrun_pos
#print axioms SHEUnified.Group19.Triangle.overrun_pos
#check @SHEUnified.Group19.Triangle.count_int
#print axioms SHEUnified.Group19.Triangle.count_int
#check @SHEUnified.Group19.Triangle.silent_prob
#print axioms SHEUnified.Group19.Triangle.silent_prob
#check @SHEUnified.Group19.Triangle.overrun_bound
#print axioms SHEUnified.Group19.Triangle.overrun_bound

