import Unified.Local20.WindowGeometry
import Unified.RenewWalsh

/-! Scaling the actual white noise after a common restart. On original
coordinates the inverse Jacobian normalization is (h sqrt h)^(-1/2). -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {h : ℝ≥0} (hh : 0 < h) (x : ℝ)

def jac (h : ℝ≥0) : ℝ := h * Real.sqrt h
def gain (h : ℝ≥0) : ℝ := (Real.sqrt (jac h))⁻¹
def backSpace (h : ℝ≥0) (x y : ℝ) := (y-x)/Real.sqrt h
def inverse (h : ℝ≥0) (x : ℝ) : Plane → Plane :=
  Prod.map (fun t => t/(h:ℝ)) (backSpace h x)

include hh in
theorem jac_pos : 0 < jac h := by
  have p : 0 < (h:ℝ) := hh
  unfold jac
  positivity

include hh in
theorem gain_sq : gain h * gain h * jac h = 1 := by
  have p := jac_pos hh
  unfold gain
  rw [← mul_inv,← sq,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

theorem div_map {d : ℝ} (hd : 0 < d) :
    (volume : Measure ℝ).map (fun t => t/d) = ENNReal.ofReal d • volume := by
  rw [show (fun t : ℝ => t/d) = (d⁻¹*·) from funext fun _ => div_eq_inv_mul ..,
    Real.map_volume_mul_left (inv_pos.mpr hd).ne',inv_inv,abs_of_pos hd]

include hh in
theorem space_map : (volume : Measure ℝ).map (backSpace h x) =
    ENNReal.ofReal (Real.sqrt h) • volume := by
  have hp : 0 < (h:ℝ) := hh
  rw [show backSpace h x = (fun t : ℝ => t/Real.sqrt h) ∘ (·-x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),(measurePreserving_sub_right _ _).map_eq,
    div_map (Real.sqrt_pos.mpr hp)]

theorem meas_back : Measurable (backSpace h x) := by unfold backSpace; fun_prop

theorem meas_inverse : Measurable (inverse h x) := by unfold inverse backSpace; fun_prop

include hh in
theorem inverse_map : (volume : Measure Plane).map (inverse h x) =
    ENNReal.ofReal (jac h) • volume := by
  have p : 0 < (h:ℝ) := hh
  rw [Measure.volume_eq_prod ℝ ℝ,inverse,
    ← Measure.map_prod_map _ _ (by fun_prop) (meas_back x),div_map p,space_map hh x,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul p.le]
  rfl

def window (A : NoiseSet) : NoiseSet where
  carrier := inverse h x ⁻¹' A.carrier
  measurable := A.measurable.preimage (meas_inverse x)
  nonnegTime := by
    intro p hp
    have a : 0 ≤ p.1/(h:ℝ) := A.nonnegTime _ hp
    simpa only [zero_mul] using (le_div_iff₀ (show 0 < (h:ℝ) from hh)).mp a
  finiteVolume := by
    rw [← Measure.map_apply (meas_inverse x) A.measurable,inverse_map hh x,
      Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top A.finiteVolume

theorem gram (A B : NoiseSet) :
    volume.real ((window hh x A).carrier ∩ (window hh x B).carrier) =
      jac h * volume.real (A.carrier ∩ B.carrier) := by
  change volume.real (inverse h x ⁻¹' (A.carrier ∩ B.carrier)) = _
  rw [Measure.real,← Measure.map_apply (meas_inverse x) (A.measurable.inter B.measurable),
    inverse_map hh x,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (jac_pos hh).le]
  rfl

def normalized (W : WhiteNoise P F) : WhiteNoise P (speed F hh) where
  value A ω := gain h * W.value (window hh x A) ω
  measurable _ := measurable_const.mul (W.measurable _)
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n (fun i => window hh x (A i)) (fun i => c i * gain h)
    refine ⟨v,?_,?_⟩
    · rw [hv]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [gram]
      calc
        _ = (gain h * gain h * jac h) * (c i * c j * volume.real
            ((A i).carrier ∩ (A j).carrier)) := by ring
        _ = _ := by rw [gain_sq hh,one_mul]
    · simpa only [mul_assoc] using he
  past s A ha := by
    have hp : 0 < (h:ℝ) := hh
    refine measurable_const.mul (W.past (h*s) _ ?_)
    intro p hA
    have l : p.1/(h:ℝ) ≤ s := ha _ hA
    rw [NNReal.coe_mul,mul_comm]
    exact (div_le_iff₀ hp).mp l
  future s := by
    have hp : 0 < (h:ℝ) := hh
    refine indep_of_indep_of_le (W.future (h*s)) le_rfl (iSup_le fun A => ?_)
    have hu : ∀ p ∈ (window hh x A.val).carrier, ((h*s:ℝ≥0):ℝ) < p.1 := by
      intro p hA
      have l : (s:ℝ) < p.1/(h:ℝ) := A.property _ hA
      rw [NNReal.coe_mul,mul_comm]
      exact (lt_div_iff₀ hp).mp l
    have hm : Measurable[futureNoise W.value (h*s)] (W.value (window hh x A.val)) :=
      Measurable.of_comap_le (le_iSup (fun B : Shift.laterBox (h*s) =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨_,hu⟩)
    exact ((measurable_const (a:=gain h)).mul hm).comap_le

def spatial (D : SpatialCell) : SpatialCell where
  carrier := backSpace h x ⁻¹' D.carrier
  measurable := D.measurable.preimage (meas_back x)
  finiteVolume := by
    rw [← Measure.map_apply (meas_back x) D.measurable,space_map hh x,
      Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top D.finiteVolume

include hh in
theorem time_back (s t : ℝ≥0) (r : ℝ) :
    r/(h:ℝ) ∈ Ioc (s:ℝ) t ↔ r ∈ Ioc ((h*s:ℝ≥0):ℝ) ((h*t:ℝ≥0):ℝ) := by
  have hp : 0 < (h:ℝ) := hh
  rw [mem_Ioc,mem_Ioc,lt_div_iff₀ hp,div_le_iff₀ hp,NNReal.coe_mul,NNReal.coe_mul,
    mul_comm (s:ℝ),mul_comm (t:ℝ)]

theorem window_rect (D : SpatialCell) (s t : ℝ≥0) :
    window hh x (D.rectangle s t) = (spatial hh x D).rectangle (h*s) (h*t) := by
  have he : (window hh x (D.rectangle s t)).carrier =
      ((spatial hh x D).rectangle (h*s) (h*t)).carrier := by
    ext p
    exact and_congr (time_back hh s t p.1) Iff.rfl
  cases a : window hh x (D.rectangle s t)
  cases b : (spatial hh x D).rectangle (h*s) (h*t)
  rw [a,b] at he
  simp only at he
  cases he
  rfl

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.gain_sq
#print axioms Unified.Local20.Window.White.gain_sq
#check @Unified.Local20.Window.White.inverse_map
#print axioms Unified.Local20.Window.White.inverse_map
#check @Unified.Local20.Window.White.gram
#print axioms Unified.Local20.Window.White.gram
#check @Unified.Local20.Window.White.normalized
#print axioms Unified.Local20.Window.White.normalized
#check @Unified.Local20.Window.White.time_back
#print axioms Unified.Local20.Window.White.time_back
#check @Unified.Local20.Window.White.window_rect
#print axioms Unified.Local20.Window.White.window_rect
