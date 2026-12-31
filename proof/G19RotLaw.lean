import G19RotSwitch
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
open Theory05.Walsh (mask mask_pred Global)
open Theory05.Walsh.Noise (global_mask After EventLaw)
open scoped symmDiff
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}
variable {r z H K : Scalar Ω}

def rotChar (V : NoiseSet → Ω → ℝ) (D : Fin n → NoiseSet) (c : Fin n → ℝ) (w : Ω) :=
  phase (∑ i, c i * V (D i) w)

theorem rotChar_meas (M : MeasurableSpace Ω) {V : NoiseSet → Ω → ℝ} (D : Fin n → NoiseSet)
    (c : Fin n → ℝ) (h : ∀ i, Measurable[M] (V (D i))) : Measurable[M] (rotChar V D c) := by
  let : MeasurableSpace Ω := M
  have he : Measurable (fun w => ∑ i, c i * V (D i) w) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h i)
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp he).mul_const _)

theorem rotChar_int {V : NoiseSet → Ω → ℝ} (D : Fin n → NoiseSet) (c : Fin n → ℝ)
    (h : ∀ i, Measurable (V (D i))) : Integrable (rotChar V D c) P :=
  Integrable.of_bound (rotChar_meas m D c h).aestronglyMeasurable 1
    (ae_of_all _ fun w => (norm_phase _).le)

theorem rotChar_factor (W : WhiteNoise P F) (D : Fin n → NoiseSet) (c : Fin n → ℝ)
    (h : ∀ i, After s (D i)) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ w in A, rotChar W.value D c w ∂P) =
      (P.real A : ℂ) * ∫ w, rotChar W.value D c w ∂P := by
  have hy : Measurable[futureNoise W.value s] (rotChar W.value D c) := by
    refine rotChar_meas _ D c ?_
    intro i
    exact Measurable.of_comap_le (le_iSup
      (fun a : {D : NoiseSet // ∀ p ∈ D.carrier, (s:ℝ)<p.1} =>
        MeasurableSpace.comap (W.value a.val) inferInstance) ⟨D i,h i⟩)
  let X := A.indicator (fun _ => (1:ℂ))
  have hx : Measurable[F s] X := measurable_const.indicator ha
  have hi : IndepFun X (rotChar W.value D c) P :=
    indep_of_indep_of_le (W.future s) hx.comap_le hy.comap_le
  have he := hi.integral_mul_eq_mul_integral
    (hx.mono (F.le s) le_rfl).aestronglyMeasurable
    (rotChar_meas m D c (fun _ => W.measurable _)).aestronglyMeasurable
  have hX : X * rotChar W.value D c = A.indicator (rotChar W.value D c) := by
    funext w
    by_cases hw : w ∈ A <;> simp [X,hw]
  rw [hX,integral_indicator (F.le _ _ ha)] at he
  rw [he,show X = _ from rfl,integral_indicator (F.le _ _ ha),setIntegral_const]
  simp [Complex.real_smul]

theorem rot_event_law (p : whitePair W B) (u : UnitWeights F 2 r z) :
    EventLaw (rotValue W B u) F P := by
  intro s d D c h A ha
  let y := rotValue W B (rotSwitch_unit u ha)
  let V := rotValue W B u
  have heq : (∫ w, rotChar W.value D c w ∂P) = normal (Theory05.Levy.gram D c) := by
    refine Eq.trans ?_ (rot_finite p (rot_id F) D c)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => rotValue_id W B (D i)] with w hw
    simp only [rotChar,hw]
  have hswitch : (∫ w, rotChar y D c w ∂P) = (∫ w, rotChar W.value D c w ∂P) :=
    (rot_finite p (rotSwitch_unit u ha) D c).trans heq.symm
  have hme := F.le _ _ ha
  have hl : (∫ w in A, rotChar y D c w ∂P) = ∫ w in A, rotChar V D c w ∂P := by
    apply setIntegral_congr_ae hme
    filter_upwards [ae_all_iff.mpr fun i => rot_switch_eq W B u ha (D i) (h i)] with w hw hw'
    simp only [rotChar,y,V,hw,ite_eq_left hw']
  have hr : (∫ w in Aᶜ, rotChar y D c w ∂P) = ∫ w in Aᶜ, rotChar W.value D c w ∂P := by
    apply setIntegral_congr_ae hme.compl
    filter_upwards [ae_all_iff.mpr fun i => rot_switch_eq W B u ha (D i) (h i)] with w hw hw'
    simp only [rotChar,y,hw,ite_eq_right (show w ∉ A from hw')]
  have hi : Integrable (rotChar y D c) P :=
    rotChar_int D c (fun _ => rotValue_meas W B (rotSwitch_unit u ha) _)
  have hj : Integrable (rotChar W.value D c) P := rotChar_int D c fun _ => W.measurable _
  rw [← integral_add_compl hme hi,← integral_add_compl hme hj,hr,hl] at hswitch
  exact (add_right_cancel hswitch).trans ((rotChar_factor W D c h ha).trans
    (congrArg ((P.real A : ℂ) * ·) heq))

def rotatedWhite [F.IsComplete P] (p : whitePair W B) (u : UnitWeights F 2 r z) :
    WhiteNoise P F where
  value := rotValue W B u
  measurable := rotValue_meas W B u
  gaussian _ D c := rot_gaussian p u D c
  past t D h := (rotHalf_past W (rot_weights u).1 t D h).add
    (rotHalf_past B (rot_weights u).2 t D h)
  future := Theory05.Walsh.Noise.future (rotValue_meas W B u) (rot_event_law p u)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotChar
#print axioms SHEUnified.Group19.Triangle.rotChar
#check @SHEUnified.Group19.Triangle.rotChar_meas
#print axioms SHEUnified.Group19.Triangle.rotChar_meas
#check @SHEUnified.Group19.Triangle.rotChar_int
#print axioms SHEUnified.Group19.Triangle.rotChar_int
#check @SHEUnified.Group19.Triangle.rotChar_factor
#print axioms SHEUnified.Group19.Triangle.rotChar_factor
#check @SHEUnified.Group19.Triangle.rot_event_law
#print axioms SHEUnified.Group19.Triangle.rot_event_law
#check @SHEUnified.Group19.Triangle.rotatedWhite
#print axioms SHEUnified.Group19.Triangle.rotatedWhite

