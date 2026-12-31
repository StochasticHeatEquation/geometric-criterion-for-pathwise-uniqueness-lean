import Unified.HeatStart
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Unified.Theory08

namespace ZoomHeat

variable {b : ℝ} {A : Set ℝ}

/-- Physical position to zoom position, with optional centre c. -/
def coord (b c y : ℝ) := (y-c) / Real.sqrt b

def state (μ : FiniteMeasure ℝ) (b k c : ℝ) : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal (b ^ (-k - 1/2)) • (μ : Measure ℝ).map (coord b c),
    Measure.smul_finite _ ENNReal.ofReal_ne_top⟩

theorem strict (hb : 0 < b) (c : ℝ) : StrictMono (coord b c) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h c) (Real.sqrt_pos.mpr hb)

theorem bounded (c : ℝ) (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (coord b c '' A) := by
  have h : Continuous (coord b c) := by unfold coord; fun_prop
  exact (hA.isCompact_closure.image h).isBounded.subset (image_mono subset_closure)

theorem open_image (hb : 0 < b) (c l r : ℝ) :
    coord b c '' Ioo l r = Ioo (coord b c l) (coord b c r) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨strict hb c hx.1,strict hb c hx.2⟩
  intro hy
  have e : coord b c (y * Real.sqrt b + c) = y := by
    rw [coord,add_sub_cancel_right,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hb).ne']
  exact ⟨_,⟨(strict hb c).lt_iff_lt.mp (hy.1.trans_eq e.symm),
    (strict hb c).lt_iff_lt.mp (e.trans_lt hy.2)⟩,e⟩

/-- Translation of the heat scaling used in CriticalGeometry.heatScale. -/
theorem shifted (hb : 0 < b) (c y x : ℝ) :
    heatKernel 1 (coord b c y - coord b c x) = Real.sqrt b * heatKernel b (y-x) := by
  rw [coord,coord,← sub_div,sub_sub_sub_cancel_right]
  simp only [heatKernel,ite_eq_left hb,ite_eq_left zero_lt_one,mul_one,div_pow,
    Real.sq_sqrt hb.le, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
  rw [show -((y-x)^2 / b) / 2 = -((y-x)^2) / (2*b) by ring]
  have hs := (Real.sqrt_pos.mpr hb).ne'
  field_simp

theorem change_window (hb : 0 < b) (c x : ℝ) (m : MeasurableSet A) :
    (∫ y in coord b c '' A, heatKernel 1 (y - coord b c x)) =
      ∫ y in A, heatKernel b (y-x) := by
  have hs := Real.sqrt_pos.mpr hb
  have der (y : ℝ) (_ : y ∈ A) :
      HasDerivWithinAt (coord b c) (1 / Real.sqrt b) A y :=
    (((hasDerivAt_id' y).sub_const c).div_const _).hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul m der (strict hb c).injective.injOn]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 1 / Real.sqrt b),shifted hb,
    ← mul_assoc,one_div,inv_mul_cancel₀ hs.ne',one_mul]

theorem pair (μ : FiniteMeasure ℝ) (hb : 0 < b) (k c : ℝ)
    {g : ℝ → ℝ} (mg : Measurable g) :
    (∫ x, g x ∂(state μ b k c : Measure ℝ)) =
      b ^ (-k - 1/2) * ∫ x, g (coord b c x) ∂(μ : Measure ℝ) := by
  change (∫ x, g x ∂(ENNReal.ofReal (b ^ (-k - 1/2)) • (μ : Measure ℝ).map (coord b c))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hb.le _),
      smul_eq_mul, integral_map (by unfold coord; fun_prop) mg.aestronglyMeasurable]

theorem point_pair (μ : FiniteMeasure ℝ) (hb : 0 < b) (k c y : ℝ) :
    (∫ x, heatKernel 1 (coord b c y - x) ∂(state μ b k c : Measure ℝ)) =
      b ^ (-k) * HeatStart.evolve μ b y := by
  rw [pair μ hb k c (g := fun x => heatKernel 1 (coord b c y - x))
    ((continuous_heatKernel zero_lt_one).measurable.comp (measurable_const.sub measurable_id))]
  simp_rw [shifted hb,integral_const_mul]
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hb,sub_add_cancel,HeatStart.evolve]

end ZoomHeat
end Unified.Theory08
