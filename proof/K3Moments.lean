import K3SquareEnd

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}

def Likelihood (P : Measure Ω) (F : Filtration ℝ≥0 m) (r δ : ℝ≥0)
    (l : Ω → ℝ) (C : ℝ) : Prop :=
  (∀ w, 0 ≤ l w) ∧ Measurable[F (r+δ)] l ∧ Integrable l P ∧
  Integrable (fun w => l w ^ 2) P ∧ P[l | F r] =ᵐ[P] (fun _ => 1) ∧
    (∀ᵐ w ∂P, P[fun z => l z ^ 2 | F r] w ≤ C)

theorem make_likelihood {l : Ω → ℝ} {C : ℝ} (pos : ∀ w, 0 ≤ l w)
    (ml : Measurable[F (r+δ)] l) (i₂ : Integrable (fun w => l w ^ 2) P)
    (h : ∀ E, MeasurableSet[F r] E → (∫ w in E, l w ∂P) = P.real E ∧
      (∫ w in E, l w ^ 2 ∂P) ≤ C * P.real E) : Likelihood P F r δ l C := by
  have i : Integrable l P := by
    by_contra bad
    have e := (h univ MeasurableSet.univ).1
    rw [setIntegral_univ,integral_undef bad] at e
    simp at e
  refine ⟨pos,ml,i,i₂,?_,?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le r) i
      (fun _ _ _ => (integrable_const (1:ℝ)).integrableOn) ?_ aestronglyMeasurable_const).symm
    intro A ma _
    rw [(h A ma).1,setIntegral_const,smul_eq_mul,mul_one]
  let Y := P[fun z => l z ^ 2 | F r]
  let A := {w | C < Y w}
  have ma : MeasurableSet[F r] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have iy : Integrable Y P := integrable_condExp
  have ic : Integrable (fun _ : Ω => C) P := integrable_const C
  have le : (∫ w in A, Y w - C ∂P) ≤ 0 := by
    rw [integral_sub iy.integrableOn ic.integrableOn,setIntegral_const,smul_eq_mul,mul_comm,sub_nonpos]
    unfold Y
    rw [setIntegral_condExp (F.le r) i₂ ma]
    exact (h A ma).2
  have q : ∀ᵐ w ∂P.restrict A, 0 ≤ Y w - C :=
    (ae_restrict_mem (F.le r _ ma)).mono fun _ hw => sub_nonneg.mpr (le_of_lt hw)
  have z := (integral_eq_zero_iff_of_nonneg_ae q (iy.sub ic).integrableOn).mp
    (le.antisymm (integral_nonneg_of_ae q))
  filter_upwards [(ae_restrict_iff' (F.le r _ ma)).mp z] with w hw
  exact le_of_not_gt fun h => (sub_pos.mpr h).ne' (hw h)

theorem square_moments (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f)) (r δ : ℝ≥0) :
    Likelihood P F r δ (squareW W sf r δ) (Real.exp (budget (-⇑f) 1 1 δ)) := by
  obtain ⟨p,m,i,h⟩ := squareW_spec W sf r δ
  exact make_likelihood (fun w => (p w).le) m i h

theorem jump_moments {a : Index} (D : MarkedPRM a P F)
    (sf : HasCompactSupport (⇑f)) (hf : ∀ x, 0 ≤ f x) (r δ : ℝ≥0) (hd : 0 < δ) :
    let V := shiftedD D r
    let B := remove a 0 δ hd f.continuous sf hf
    Likelihood P F r δ (L V B) (Real.exp ((Unified.Stable.intensity a).real B.carrier)) := by
  intro V B
  obtain ⟨p,m,h,_⟩ := commonN_spec D sf hf r δ hd
  apply make_likelihood p m _ (fun E me => ⟨(h E me).1,(h E me).2.le⟩)
  by_contra bad
  have e := (h univ MeasurableSet.univ).2
  rw [setIntegral_univ,integral_undef bad] at e
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at e
  exact (Real.exp_pos _).ne e

def exponent (a γ : ℝ) := (3-a)/(2*(a-a*γ))
theorem exponent_pos {a γ : ℝ} (ha : 1 < a) (hb : a ≤ 2) (hg : γ < 1) :
    0 < exponent a γ :=
  div_pos (by linarith) (mul_pos (by norm_num)
    (sub_pos.mpr (mul_lt_of_lt_one_right (by linarith) hg)))

#print axioms make_likelihood
#print axioms square_moments
#print axioms jump_moments
#print axioms exponent_pos
end SHEUnified.K3.Fixed