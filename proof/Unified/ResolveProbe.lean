import Unified.RebaseLaw

/-! The Laplace probes used in the resolvent. Heat propagation is
parametrized by the standard deviation w, so the mass bound on the height
is proportional to 1/w even for approximations of point masses. -/
open MeasureTheory SheTheorem Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

abbrev State := FiniteMeasure ℝ
abbrev Law := Measure State

structure Probe where
  f : ℝ →ᵇ ℝ
  pos : ∀ x, 0 ≤ f x
  int : Integrable f

namespace Probe
def zero : Probe := ⟨0, fun _ => le_rfl, integrable_zero _ _ _⟩

variable (g : Probe)
def mass := ∫ x, g.f x
theorem mass_nonneg : 0 ≤ g.mass := integral_nonneg g.pos

def test (μ : State) := exp (-Gaussian.pair μ g.f)
theorem pair_nonneg (μ : State) : 0 ≤ Gaussian.pair μ g.f := integral_nonneg g.pos

theorem pair_measurable : Measurable (fun μ : State => Gaussian.pair μ g.f) := by
  have hl := (Measure.measurable_lintegral g.f.continuous.measurable.ennreal_ofReal).comp
    (show Measurable (fun μ : State => (μ:Measure ℝ)) from measurable_subtypeVal)
  convert hl.ennreal_toReal using 1
  funext μ
  symm
  change (∫⁻ x, ENNReal.ofReal (g.f x) ∂(μ:Measure ℝ)).toReal = _
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ g.pos)
    g.f.continuous.aestronglyMeasurable).symm

theorem measurable : Measurable g.test := g.pair_measurable.neg.exp
theorem positive (μ : State) : 0 ≤ g.test μ := (exp_pos _).le
theorem bound (μ : State) : g.test μ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (g.pair_nonneg μ))
theorem norm_bound (μ : State) : ‖g.test μ‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (g.positive μ)]
  exact g.bound μ

theorem integrable (P : Law) [IsFiniteMeasure P] : Integrable g.test P :=
  .of_bound g.measurable.aestronglyMeasurable 1 (ae_of_all _ g.norm_bound)

def result (P : Law) := ∫ μ, g.test μ ∂P
theorem result_bounds (P : Law) [IsFiniteMeasure P] :
    g.result P ∈ Icc 0 (P.real univ) :=
  ⟨integral_nonneg g.positive,
    (integral_mono (g.integrable P) (integrable_const (1:ℝ)) g.bound).trans_eq
      (by rw [integral_const,smul_eq_mul,mul_one])⟩

theorem smooth_def {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Mild.heat g.f r x = ∫ y, heatKernel r (x-y) * g.f y := by
  unfold Mild.heat
  rw [← HeatStart.kernel_scaling g.f hr x]
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub x y,heatKernel_neg]

theorem smooth_mass (w : ℝ) :
    Integrable (Mild.heat g.f (w^2)) ∧ (∫ x, Mild.heat g.f (w^2) x) = g.mass := by
  rcases (sq_nonneg w).eq_or_lt with h|h
  · simpa only [← h,funext (Mild.heat_zero g.f)] using And.intro g.int (show (∫ x, g.f x) = g.mass from rfl)
  rw [funext (g.smooth_def h)]
  exact Absorption.smooth_mass g.f.continuous.measurable g.int g.pos h

def smooth (w : ℝ) : Probe where
  f := .ofNormedAddCommGroup (Mild.heat g.f (w^2))
    ((Mild.heat_cont g.f).comp (continuous_const.prodMk continuous_id))
    ‖g.f‖ (Mild.heat_bound g.f _)
  pos _ := integral_nonneg fun _ => g.pos _
  int := (g.smooth_mass w).1

@[simp] theorem mass_smooth (w : ℝ) : (g.smooth w).mass = g.mass := (g.smooth_mass w).2
@[simp] theorem result_smooth_zero (P : Law) : (g.smooth 0).result P = g.result P := by
  have he : (g.smooth 0).f = g.f := by
    ext x
    change Mild.heat g.f (0^2) x = _
    simp
  simp only [result,test,he]

theorem smooth_result_cont (P : Law) [IsFiniteMeasure P] :
    Continuous (fun w => (g.smooth w).result P) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  refine continuousAt_of_dominated (F:=fun w => (g.smooth w).test) (bound:=fun _ => 1)
    (.of_forall fun u => (g.smooth u).measurable.aestronglyMeasurable)
    (.of_forall fun u => ae_of_all _ (g.smooth u).norm_bound)
    (integrable_const _) (ae_of_all _ fun μ => ?_)
  exact (((Mild.pair_heat_cont μ g.f).comp (continuous_id.pow 2)).neg.rexp).continuousAt

theorem smooth_cap {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (g.smooth w).f x ≤ w⁻¹ * g.mass := by
  change Mild.heat g.f (w^2) x ≤ _
  have h := sq_pos_of_pos hw
  rw [g.smooth_def h, mass,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (heatKernel_nonneg _ _) (g.pos y))
    (g.int.const_mul _) (ae_of_all _ fun y => mul_le_mul_of_nonneg_right ?_ (g.pos y))
  refine (heatKernel_le_at_zero h _).trans ?_
  simp only [heatKernel,ite_eq_left h,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,
    zero_div,exp_zero,mul_one]
  exact inv_anti₀ hw ((Real.sqrt_sq hw.le).ge.trans (Real.sqrt_le_sqrt
    (le_mul_of_one_le_left h.le (by linarith [pi_gt_three]))))

variable {a L : ℝ}
theorem height_power (ha : 1 ≤ a) (ha' : a ≤ 2) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hm : g.mass ≤ L) (x : ℝ) :
    (g.smooth w).f x ^ a ≤ ((1+L)/w) * (g.smooth w).f x := by
  let z := (g.smooth w).f x
  have hz : 0 ≤ z := (g.smooth w).pos x
  have hL := g.mass_nonneg.trans hm
  have hb : z ≤ (1+L)/w := by
    rw [div_eq_inv_mul]
    exact (g.smooth_cap hw x).trans (mul_le_mul_of_nonneg_left (hm.trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity))
  rcases le_total z 1 with h|h
  · have he : z^a ≤ z := by
      rcases hz.eq_or_lt with h0|h0
      · rw [← h0,zero_rpow (zero_lt_one.trans_le ha).ne']
      exact (rpow_le_rpow_of_exponent_ge h0 h ha).trans_eq (rpow_one _)
    exact he.trans (le_mul_of_one_le_left hz ((one_le_div hw).mpr (by linarith)))
  exact (rpow_le_rpow_of_exponent_le h ha').trans
    ((rpow_two z).le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hb hz))

end Probe
end Unified.Resolve
