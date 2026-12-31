import Unified.Local16.WeightedInitial
import Unified.ConvKernel

/-! The real L² bounds on the two terms of the mild formula. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

variable {D δ v M : ℝ}

def C := Real.sqrt (factor 2 * 4)

theorem C_nonneg : 0 ≤ C := Real.sqrt_nonneg _

theorem C_sq : C ^ 2 = factor 2 * 4 := Real.sq_sqrt (by unfold factor; positivity)

theorem bridgeC_eq : bridgeC = ENNReal.ofReal C := by
  rw [bridgeC,C,Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg
    (by unfold factor; positivity) (by norm_num)]

private theorem norm_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (v δ : ℝ) :
    eLpNorm f 2 (strip v δ) =
      (∫⁻ p, ENNReal.ofReal (f p) ^ (2:ℝ) ∂strip v δ) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _)]

theorem causal_norm (hD : 4 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ δ) (hu : δ < 1) (z : ℝ) :
    MemLp (causal D v z) 2 (strip v δ) ∧
    eLpNorm (causal D v z) 2 (strip v δ) ≤ ENNReal.ofReal (C * w D (v,z)) := by
  have hm : Measurable (causal D v z) := by
    simp_rw [funext (causal_eq hD (hv'.trans_lt hu) z)]
    exact measurable_const.mul (measurable_quotient D v z)
  have hn : ∀ p, 0 ≤ causal D v z p :=
    fun p => mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  have hw : 0 ≤ w D (v,z) := heatKernel_nonneg _ _
  suffices h : eLpNorm (causal D v z) 2 (strip v δ) ≤ ENNReal.ofReal (C * w D (v,z)) from
    ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (h.trans_lt ENNReal.ofReal_lt_top), h⟩
  rw [norm_eq hm hn]
  apply (ENNReal.rpow_le_rpow (causal_sq hD hv hv' hu z) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [← C_sq, ← mul_pow, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg C_nonneg hw)]

def flow (μ : FiniteMeasure ℝ) (D : ℝ) (p : ℝ × ℝ) := w D p * HeatStart.evolve μ p.1 p.2

theorem flow_nonneg (μ : FiniteMeasure ℝ) (D : ℝ) (p : ℝ × ℝ) : 0 ≤ flow μ D p :=
  mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg μ _ _)

theorem measurable_flow (μ : FiniteMeasure ℝ) (D : ℝ) : Measurable (flow μ D) := by
  have he : flow μ D = fun p => (initial μ D p).toReal :=
    funext fun p => (ENNReal.toReal_ofReal (flow_nonneg μ D p)).symm
  rw [he]
  exact (measurable_initial μ D).ennreal_toReal

theorem flow_norm (μ : FiniteMeasure ℝ) (hD : 4 ≤ D) (hδ : 0 ≤ δ) (hu : δ < 1)
    (hm : (∫ z, heatKernel D z ∂μ.toMeasure) ≤ M) :
    MemLp (flow μ D) 2 (strip 0 δ) ∧
    eLpNorm (flow μ D) 2 (strip 0 δ) ≤ ENNReal.ofReal (2 * C * M) := by
  have hf := measurable_flow μ D
  suffices h : eLpNorm (flow μ D) 2 (strip 0 δ) ≤ ENNReal.ofReal (2 * C * M) from
    ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (h.trans_lt ENNReal.ofReal_lt_top), h⟩
  rw [norm_eq hf (flow_nonneg μ D)]
  apply (initial_bound μ hD hδ hu).trans
  rw [bridgeC_eq, ← ENNReal.ofReal_mul C_nonneg,mul_comm 2 C,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((heat_half μ (by linarith : 0 < D)).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))) C_nonneg)

end Unified.Local16.Weighted
