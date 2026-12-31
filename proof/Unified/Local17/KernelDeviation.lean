import Unified.Local17.DriverStrips
/- Adapt 24c8b2aa KernelDeviation to PathData and the realized state law. -/

/- Centered L¹ estimates at an arbitrary delay. The normalization uses the
original pole h even when the conditional heat evolution starts later. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  G17Closed.Actual G17Closed.Joint G17Closed.Weighted TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

open Unified.Mild
local notation "FM" => FiniteMeasure ℝ
universe v
variable {h k r α γ C : ℝ} {T : ℝ≥0} {μ : FM} {a : Index}

noncomputable def heatRead (h k r x : ℝ) (μ : FM) :=
  h^(-k) * HeatStart.evolve μ r x

theorem heatReadMeas (hr : 0 < r) (h k x : ℝ) :
    Measurable (heatRead h k r x) :=
  (Shift.Endpoint.measurable_evolve measurable_id hr x).const_mul _

theorem heatReadPos (hh : 0 < h) (k r x : ℝ) (μ : FM) : 0 ≤ heatRead h k r x μ :=
  mul_nonneg (by positivity) (HeatStart.nonneg _ _ _)

noncomputable def deviation (P : Measure FM) (μ : FM) (T : ℝ≥0) (k γ C : ℝ) : Prop :=
  ∀ r h x : ℝ, (T:ℝ) < r → r ≤ h →
    let f := fun ν => |heatRead h k (r-T) x ν - heatRead h k r x μ|
    Integrable f P ∧ (∫ ν, f ν ∂P) ≤ C * (1+(heatRead h k r x μ)^γ)

theorem zeroDeviation (hc : 0 ≤ C) (T : ℝ≥0) (k γ : ℝ) :
    deviation (Measure.dirac 0) 0 T k γ C := by
  intro r h x hr rh f
  have mf : Measurable f := ((heatReadMeas (sub_pos.mpr hr) h k x).sub_const _).norm
  refine ⟨integrable_dirac' mf.stronglyMeasurable (by finiteness),?_⟩
  rw [integral_dirac' _ _ mf.stronglyMeasurable]
  simp only [f,heatRead,HeatStart.evolve,FiniteMeasure.toMeasure_zero,integral_zero_measure,
    mul_zero,sub_zero,abs_zero]
  positivity

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {J : Test → Ω → ℝ} {u : Paths.Field Ω}

omit [IsProbabilityMeasure P] in
theorem meanDeviation (path : Paths.PathData P F α μ X u)
    (op : Operator P X T J) (bound : SmoothedBound P μ J T k γ 1 C)
    (hk : 0 ≤ k) (hg : γ ≤ 1) (hc : 0 ≤ C) :
    deviation (P.map (X T)) μ T k γ C := by
  intro r h x hr rh f
  have pr := (NNReal.coe_nonneg T).trans_lt hr
  have ph := pr.trans_le rh
  let z := HeatStart.evolve μ r x / r^k
  let b := r^k * h^(-k)
  have pz : 0 ≤ z := div_nonneg (HeatStart.nonneg _ _ _) (by positivity)
  have pb : 0 < b := by unfold b; positivity
  have sb : b ≤ 1 := by
    rw [show b = r^k / h^k by unfold b; rw [Real.rpow_neg ph.le,div_eq_mul_inv]]
    exact div_le_one_of_le₀ (Real.rpow_le_rpow pr.le rh hk) (by positivity)
  have hb : b ≤ b^γ := (Real.rpow_one b).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge pb sb hg)
  have hz : heatRead h k r x μ = b*z := by
    unfold heatRead b z
    field_simp
  have mf : Measurable f := ((heatReadMeas (sub_pos.mpr hr) h k x).sub_const _).norm
  have mt : Measurable (X T) := path.adapted.measurable
  let g (w : Ω) := (HeatStart.evolve (X T w) (r-T) x - HeatStart.evolve μ r x)/r^k
  have eg : g =ᵐ[P] fun w => J (onTime T (MildKernel.φ r x)) w / r^k := by
    filter_upwards [op.smoothed path.cadlag path.initial hr x] with w hw
    simp [g,hw]
  have norm : eLpNorm g 1 P ≤ ENNReal.ofReal (C*(1+z^γ)) := by
    rw [eLpNorm_congr_ae eg]
    simpa only [ENNReal.ofReal_one] using bound r hr x
  have ig := memLp_one_iff_integrable.mp
    ((memLp_iff_eLpNorm_of_pos zero_lt_one).mpr (norm.trans_lt ENNReal.ofReal_lt_top))
  rw [eLpNorm_one_eq_lintegral_eNorm ig.aestronglyMeasurable] at norm
  have bg := ENNReal.toReal_mono ENNReal.ofReal_ne_top norm
  rw [← integral_norm_eq_lintegral_eNorm ig.aestronglyMeasurable,ENNReal.toReal_ofReal
    (by positivity)] at bg
  have ef : (fun w => f (X T w)) = fun w => b * ‖g w‖ := by
    ext w
    rw [Real.norm_eq_abs,← abs_of_pos pb,← abs_mul]
    unfold f heatRead b g
    congr 1
    field_simp
  rw [integrable_map_measure mf.aestronglyMeasurable mt.aemeasurable,
    integral_map mt.aemeasurable mf.aestronglyMeasurable,Function.comp_def,ef,integral_const_mul,hz,
    Real.mul_rpow pb.le pz]
  refine ⟨ig.norm.const_mul _,(mul_le_mul_of_nonneg_left bg pb.le).trans ?_⟩
  rw [mul_left_comm,mul_add,mul_one]
  exact mul_le_mul_of_nonneg_left
    (add_le_add sb (mul_le_mul_of_nonneg_right hb (by positivity))) hc

theorem actual_deviation {K : Physical.Law} (actual : Physical.actualLaw.{v} K α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ≥0) (ν : FM),
      deviation (K d ν) ν d (Physical.powerIndex α γ) γ C := by
  have hk : 0 ≤ Physical.powerIndex α γ :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans (Physical.power_half actual)
  have hz := (Physical.actual_states actual).2.2
  rcases actual with ⟨hg,rfl,rfl,ex⟩ | ⟨a,hg,rfl,rfl,ex⟩
  · refine ⟨whiteBound γ 1, ENNReal.toReal_nonneg, fun d ν => ?_⟩
    by_cases e : ν = 0
    · rw [e,hz]
      exact zeroDeviation ENNReal.toReal_nonneg _ _ _
    obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex ν e
    obtain ⟨J,op,b⟩ := gaussian_smoothed sol (q:=1) le_rfl d
    rw [← Shift.white_from_state (Shift.white_start_iff.mp sol).2 d]
    exact meanDeviation sol.paths op b hk hg.2.le ENNReal.toReal_nonneg
  · refine ⟨jumpBound a γ 1, ENNReal.toReal_nonneg, fun d ν => ?_⟩
    by_cases e : ν = 0
    · rw [e,hz]
      exact zeroDeviation ENNReal.toReal_nonneg _ _ _
    obtain ⟨Ω,m,P,pr,F,ir,ic,D,X,u,sol⟩ := ex ν e
    obtain ⟨J,op,b⟩ := stable_smoothed sol (q:=1) le_rfl a.property.1 d
    rw [← Shift.jump_from_state (Shift.jump_start_iff.mp sol).2 d]
    exact meanDeviation sol.paths op b hk hg.2.le ENNReal.toReal_nonneg

end Unified.Local17.Bands

#check Unified.Local17.Bands.heatRead
#print axioms Unified.Local17.Bands.heatRead
#check Unified.Local17.Bands.heatReadMeas
#print axioms Unified.Local17.Bands.heatReadMeas
#check Unified.Local17.Bands.heatReadPos
#print axioms Unified.Local17.Bands.heatReadPos
#check Unified.Local17.Bands.deviation
#print axioms Unified.Local17.Bands.deviation
#check Unified.Local17.Bands.zeroDeviation
#print axioms Unified.Local17.Bands.zeroDeviation
#check Unified.Local17.Bands.meanDeviation
#print axioms Unified.Local17.Bands.meanDeviation
#check Unified.Local17.Bands.actual_deviation
#print axioms Unified.Local17.Bands.actual_deviation
