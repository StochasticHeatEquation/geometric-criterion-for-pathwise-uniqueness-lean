import PositiveJumps

/- Centered L¹ estimates at an arbitrary delay. The normalization uses the
original pole h even when the conditional heat evolution starts later. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

open Unified.Mild
local notation "FM" => FiniteMeasure ℝ
universe v
variable {h k r α γ C : ℝ} {T : ℝ≥0} {μ : FM} {a : Index}

noncomputable def heatRead (h k r x : ℝ) (μ : FM) :=
  h^(-k) * HeatStart.evolve μ r x

theorem heatReadMeas (hr : 0 < r) (h k x : ℝ) :
    Measurable (heatRead h k r x) :=
  (atRight (g:=fun ν => HeatStart.evolve ν r) (shiftedMeas hr) x).const_mul _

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
theorem meanDeviation (path : Paths.WeakData P F α μ X u)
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

variable {K : Kernel FM FM}

theorem whiteDeviation (law : whiteOutput.{v} γ T K) (hk : 0 ≤ scaling 2 γ) (μ : FM) :
    deviation (K μ) μ T (scaling 2 γ) γ (whiteBound γ 1) := by
  rcases law μ with ⟨rfl,z⟩|⟨S,mS,Q,pQ,G,r,c,W,Y,u,sol,e⟩
  · rw [z]
    exact zeroDeviation ENNReal.toReal_nonneg _ _ _
  obtain ⟨J,op,b⟩ := gaussian_smoothed sol (q:=1) le_rfl T
  rw [← e]
  exact meanDeviation sol.paths op b hk sol.admissible.2.le ENNReal.toReal_nonneg

theorem jumpDeviation (law : jumpOutput.{v} a γ T K) (hk : 0 ≤ scaling a.val γ) (μ : FM) :
    deviation (K μ) μ T (scaling a.val γ) γ (jumpBound a γ 1) := by
  rcases law μ with ⟨rfl,z⟩|⟨S,mS,Q,pQ,G,r,c,D,Y,u,sol,e⟩
  · rw [z]
    exact zeroDeviation ENNReal.toReal_nonneg _ _ _
  obtain ⟨J,op,b⟩ := stable_smoothed sol (q:=1) le_rfl a.property.1 T
  rw [← e]
  exact meanDeviation sol.paths op b hk sol.admissible.2.le ENNReal.toReal_nonneg

end CriticalGeometry
