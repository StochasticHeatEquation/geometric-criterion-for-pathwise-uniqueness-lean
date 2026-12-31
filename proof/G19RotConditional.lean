import G19RotSlab
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}

set_option maxHeartbeats 210000
theorem rot_past (pair : whitePair W B) {k : ℕ}
    (D : Fin n → NoiseSet) (E : Fin k → NoiseSet)
    (b : Ω → Fin n → ℝ) (e : Ω → Fin k → ℝ) (Y : Ω → ℂ)
    (hb : Measurable[F s] b) (he : Measurable[F s] e) (hy : Measurable[F s] Y)
    (hD : Measurable[futureNoise W.value s] (fun w i => W.value (D i) w))
    (hE : Measurable[futureNoise B.value s] (fun w i => B.value (E i) w))
    (ht : Integrable (fun w => Y w * (rotLinear D (b w) (fun i => W.value (D i) w) *
      rotLinear E (e w) (fun i => B.value (E i) w))) P) :
    (∫ w, Y w * (rotLinear D (b w) (fun i => W.value (D i) w) *
      rotLinear E (e w) (fun i => B.value (E i) w)) ∂P) = ∫ w, Y w ∂P := by
  let U := fun w => (Y w,b w,e w)
  let V := fun w => (fun i => W.value (D i) w,fun i => B.value (E i) w)
  have hu : Measurable[F s] U := hy.prodMk (hb.prodMk he)
  have hv : Measurable[futureNoise W.value s ⊔ futureNoise B.value s] V :=
    (hD.mono le_sup_left le_rfl).prodMk (hE.mono le_sup_right le_rfl)
  have hDW : Measurable (fun w i => W.value (D i) w) := Measurable.of_eval fun i => W.measurable _
  have hEB : Measurable (fun w i => B.value (E i) w) := Measurable.of_eval fun i => B.measurable _
  have hv' : Measurable V := hDW.prodMk hEB
  have h : IndepFun U V P := indep_of_indep_of_le (pair.2 s) hu.comap_le hv.comap_le
  let J := fun (p : ℂ × (Fin n → ℝ) × (Fin k → ℝ)) (v : (Fin n → ℝ) × (Fin k → ℝ)) =>
    p.1 * (rotLinear D p.2.1 v.1 * rotLinear E p.2.2 v.2)
  have hm : Measurable (Function.uncurry J) := by
    unfold Function.uncurry J rotLinear rotPhi phase normal Theory05.Levy.gram
    fun_prop
  refine rot_mix (hu.mono (F.le _) le_rfl) hv' h J hm ht (K:=Prod.fst) measurable_fst ?_
  intro a
  unfold J V
  rw [integral_const_mul,rot_fixed_pair pair,mul_one]

def rotCut (W : WhiteNoise P F) (a : ElementarySlab P F s) (t : ℝ≥0) (C : Set Ω) (w : Ω) : ℂ :=
  open Classical in
  if w ∈ C then rotPhi (a.integral W t w) (cost a t w) else 1

def rotCoeff (a : ElementarySlab P F s) (C : Set Ω) (w : Ω) (i : Fin a.count) :=
  C.indicator (a.coeff i) w

theorem rotCoeff_meas (a : ElementarySlab P F s) {C : Set Ω} (hc : MeasurableSet[F s] C) :
    Measurable[F s] (rotCoeff a C) := by
  let : MeasurableSpace Ω := F s
  exact Measurable.of_eval fun i => (a.measurable i).indicator hc

theorem rotCut_eq (W : WhiteNoise P F) (a : ElementarySlab P F s) (t : ℝ≥0)
    (C : Set Ω) (w : Ω) :
    rotCut W a t C w = rotLinear (rects a t) (rotCoeff a C w) (fun i => W.value (rects a t i) w) := by
  by_cases h : w ∈ C
  · simp only [rotCut,ite_eq_left h,rotLinear,rotCoeff,Theory05.Levy.gram,indicator_of_mem h,
      ElementarySlab.integral,blockIntegral,Gaussian.WalshExp.cost,Gaussian.WalshExp.gram,rects]
  simp [rotCut,h,rotLinear,rotCoeff,Theory05.Levy.gram,rotPhi,phase,normal]

theorem rotCut_meas (W : WhiteNoise P F) (a : ElementarySlab P F s) (hst : s ≤ t)
    {C : Set Ω} (hc : MeasurableSet[F s] C) : Measurable[F t] (rotCut W a t C) := by
  classical
  have hi : Measurable[F t] (a.integral W t) := by
    let : MeasurableSpace Ω := F t
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((a.measurable j).mono (F.mono hst) le_rfl).mul (W.past _ _ fun _ hp => hp.1.2)
  have hg : Measurable[F t] (cost a t) := (cost_meas a t).mono (F.mono hst) le_rfl
  have hv : Measurable[F t] (fun w => rotPhi (a.integral W t w) (cost a t w)) := by
    unfold rotPhi phase normal
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hi).mul_const _)).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hg.neg).neg.div_const _))
  exact Measurable.ite (F.mono hst _ hc) hv measurable_const

theorem rot_slab (pair : whitePair W B) (a b : ElementarySlab P F s)
    (t : ℝ≥0) {C D : Set Ω} (hc : MeasurableSet[F s] C) (hd : MeasurableSet[F s] D)
    {Y : Ω → ℂ} (hy : Measurable[F s] Y)
    (ht : Integrable (fun w => Y w * (rotCut W a t C w * rotCut B b t D w)) P) :
    (∫ w, Y w * (rotCut W a t C w * rotCut B b t D w) ∂P) = ∫ w, Y w ∂P := by
  simp only [rotCut_eq] at ht ⊢
  exact rot_past pair (rects a t) (rects b t) (rotCoeff a C) (rotCoeff b D) Y (rotCoeff_meas a hc) (rotCoeff_meas b hd)
    hy (noise_meas W a t) (noise_meas B b t) ht

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_past
#print axioms SHEUnified.Group19.Triangle.rot_past
#check @SHEUnified.Group19.Triangle.rotCut
#print axioms SHEUnified.Group19.Triangle.rotCut
#check @SHEUnified.Group19.Triangle.rotCoeff
#print axioms SHEUnified.Group19.Triangle.rotCoeff
#check @SHEUnified.Group19.Triangle.rotCoeff_meas
#print axioms SHEUnified.Group19.Triangle.rotCoeff_meas
#check @SHEUnified.Group19.Triangle.rotCut_eq
#print axioms SHEUnified.Group19.Triangle.rotCut_eq
#check @SHEUnified.Group19.Triangle.rotCut_meas
#print axioms SHEUnified.Group19.Triangle.rotCut_meas
#check @SHEUnified.Group19.Triangle.rot_slab
#print axioms SHEUnified.Group19.Triangle.rot_slab

