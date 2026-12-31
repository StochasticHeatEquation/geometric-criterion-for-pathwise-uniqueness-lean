import G19RotationBridge
import Unified.ResolveWalshLimit
import Unified.Theory05.NoiseFuture
import Unified.Theory05.WalshMask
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

def rotPhi (x v : ℝ) : ℂ := phase x * normal (-v)

theorem rotPhi_mul (x v y u : ℝ) :
    rotPhi (x+y) (v+u) = rotPhi x v * rotPhi y u := by
  rw [rotPhi,phase_add,neg_add,normal_add,rotPhi,rotPhi]
  ring

theorem rotPhi_norm (x v : ℝ) : ‖rotPhi x v‖ = Real.exp (v/2) := by
  rw [rotPhi,norm_mul,norm_phase,one_mul,normal,Complex.norm_exp]
  simp

theorem rotPhi_cont : Continuous (fun p : ℝ × ℝ => rotPhi p.1 p.2) := by
  unfold rotPhi phase normal
  fun_prop

theorem rot_fixed (W : WhiteNoise P F) (D : Fin n → NoiseSet) (b : Fin n → ℝ) :
    (∫ w, rotPhi (∑ i, b i * W.value (D i) w) (Theory05.Levy.gram D b) ∂P) = 1 := by
  let X := fun w => ∑ i, b i * W.value (D i) w
  obtain ⟨v,hv,hlaw⟩ := W.gaussian n D b
  have hm : Measurable X := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (W.measurable (D i))
  have he : (∫ w, phase (X w) ∂P) = normal (Theory05.Levy.gram D b) := by
    have hx := charFun_gaussianReal (μ:=0) (v:=v) 1
    rw [← hlaw,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)] at hx
    simpa [phase,normal,show (v:ℝ) = Theory05.Levy.gram D b from hv,neg_div] using hx
  change (∫ w, phase (X w) * normal (-Theory05.Levy.gram D b) ∂P) = _
  rw [integral_mul_const,he,← normal_add,add_neg_cancel]
  simp [normal]

def rotLinear (D : Fin n → NoiseSet) (b v : Fin n → ℝ) : ℂ :=
  rotPhi (∑ i, b i * v i) (Theory05.Levy.gram D b)

theorem rotLinear_meas (D : Fin n → NoiseSet) : Measurable (Function.uncurry (rotLinear D)) := by
  unfold Function.uncurry rotLinear rotPhi phase normal Theory05.Levy.gram
  fun_prop

theorem rot_fixed_pair (pair : whitePair W B) {k : ℕ}
    (D : Fin n → NoiseSet) (E : Fin k → NoiseSet) (b : Fin n → ℝ) (e : Fin k → ℝ) :
    (∫ w, rotLinear D b (fun i => W.value (D i) w) *
      rotLinear E e (fun i => B.value (E i) w) ∂P) = 1 := by
  let X := fun f : NoiseSet → ℝ => rotLinear D b (f ∘ D)
  let Y := fun f : NoiseSet → ℝ => rotLinear E e (f ∘ E)
  have hx : Measurable X := by
    unfold X rotLinear rotPhi phase normal Function.comp
    fun_prop
  have hy : Measurable Y := by
    unfold Y rotLinear rotPhi phase normal Function.comp
    fun_prop
  have eq := (pair.1.comp hx hy).integral_mul_eq_mul_integral
    (hx.comp (Measurable.of_eval W.measurable)).aestronglyMeasurable
    (hy.comp (Measurable.of_eval B.measurable)).aestronglyMeasurable
  refine eq.trans ?_
  change ((∫ w, rotLinear D b (fun i => W.value (D i) w) ∂P) *
    ∫ w, rotLinear E e (fun i => B.value (E i) w) ∂P) = 1
  unfold rotLinear
  rw [rot_fixed,rot_fixed,one_mul]

theorem rot_mix {T L : Type*} [MeasurableSpace T] [MeasurableSpace L]
    {U : Ω → T} {V : Ω → L} (hu : Measurable U) (hv : Measurable V)
    (hi : IndepFun U V P) (J : T → L → ℂ) (hj : Measurable (Function.uncurry J))
    (ht : Integrable (fun w => J (U w) (V w)) P)
    {K : T → ℂ} (hk : Measurable K) (he : ∀ a, (∫ w, J a (V w) ∂P) = K a) :
    (∫ w, J (U w) (V w) ∂P) = ∫ w, K (U w) ∂P := by
  have ht' : Integrable (Function.uncurry J) ((P.map U).prod (P.map V)) := by
    rw [← hi.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,
      integrable_map_measure hj.aestronglyMeasurable (hu.prodMk hv).aemeasurable]
    exact ht
  change (∫ w, Function.uncurry J (U w,V w) ∂P) = _
  rw [← integral_map (hu.prodMk hv).aemeasurable hj.aestronglyMeasurable,
    hi.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable, integral_prod _ ht',
    ← integral_map hu.aemeasurable hk.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  change (∫ v, J a v ∂P.map V) = _
  have hme : Measurable (J a) := hj.comp measurable_prodMk_left
  rw [integral_map hv.aemeasurable hme.aestronglyMeasurable]
  exact he _

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotPhi
#print axioms SHEUnified.Group19.Triangle.rotPhi
#check @SHEUnified.Group19.Triangle.rotPhi_mul
#print axioms SHEUnified.Group19.Triangle.rotPhi_mul
#check @SHEUnified.Group19.Triangle.rotPhi_norm
#print axioms SHEUnified.Group19.Triangle.rotPhi_norm
#check @SHEUnified.Group19.Triangle.rotPhi_cont
#print axioms SHEUnified.Group19.Triangle.rotPhi_cont
#check @SHEUnified.Group19.Triangle.rot_fixed
#print axioms SHEUnified.Group19.Triangle.rot_fixed
#check @SHEUnified.Group19.Triangle.rotLinear
#print axioms SHEUnified.Group19.Triangle.rotLinear
#check @SHEUnified.Group19.Triangle.rotLinear_meas
#print axioms SHEUnified.Group19.Triangle.rotLinear_meas
#check @SHEUnified.Group19.Triangle.rot_fixed_pair
#print axioms SHEUnified.Group19.Triangle.rot_fixed_pair
#check @SHEUnified.Group19.Triangle.rot_mix
#print axioms SHEUnified.Group19.Triangle.rot_mix

