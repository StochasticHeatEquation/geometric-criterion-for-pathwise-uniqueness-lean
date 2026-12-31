import Unified.DotTakeover.G04Laplace.G04DualPaymentR1
import Actual.EndpointNoise
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
set_option maxHeartbeats 1500000
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {γ a : ℝ} {r T : ℝ≥0}

/-- Expected actual terminal-probe clock in a positive-time window.
The physical tail runs from r to T, not from the original initial time. -/
theorem terminal_tail_clock_bound (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < a) (ha' : a ≤ 2) (hg : 0 ≤ γ) (hrT : r < T)
    (M : ℝ≥0∞)
    (hm : ∀ᵐ p ∂(volume.restrict (Ioc (r:ℝ) (T:ℝ))).prod volume,
      (∫⁻ ξ, (u p.1.toNNReal ξ p.2:ℝ≥0∞)^(a*γ) ∂P) ≤ M) (x : ℝ) :
    (∫⁻ ω, Tail.clock a r T (probe u γ T x T) ω ∂P) ≤
      ENNReal.ofReal (bracket a * ((T:ℝ)-r)^((3-a)/2)) * M := by
  let η := (volume.restrict (Ioc (r:ℝ) (T:ℝ))).prod (volume : Measure ℝ)
  let g := fun (ω:Ω) (p:ℝ×ℝ) => ‖probe u γ T x T p.1.toNNReal ω p.2‖ₑ^a
  let k := fun p : ℝ × ℝ => ENNReal.ofReal (heatKernel ((T:ℝ)-p.1) (x-p.2))^a
  have hp : Tail.Pred F (probe u γ T x T) :=
    Gaussian.predictable_integrand hu γ (terminal_meas T x)
  have hgm : Measurable (Function.uncurry g) := hp.meas.eNorm.pow_const _
  have hkm : Measurable k := by
    unfold k heatKernel
    apply Measurable.pow_const _ _
    apply Measurable.ennreal_ofReal
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst)) ?_ measurable_const
    fun_prop
  have he : (fun ω => Tail.clock a r T (probe u γ T x T) ω) =
      fun ω => ∫⁻ p, g ω p ∂η := by
    funext ω
    have hω : Measurable (g ω) := by
      change Measurable (fun p : ℝ × ℝ => Function.uncurry g (ω,p))
      exact @Measurable.comp _ _ _ _ _ _ (Function.uncurry g) (fun p : ℝ × ℝ => (ω,p)) hgm measurable_prodMk_left
    unfold η
    rw [lintegral_prod _ hω.aemeasurable]
    rfl
  rw [he,lintegral_lintegral_swap hgm.aemeasurable]
  have hpT : ∀ᵐ p ∂η, p.1 ∈ Ioc (r:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hbound : (∫⁻ p, ∫⁻ ω, g ω p ∂P ∂η) ≤ ∫⁻ p, k p * M ∂η := by
    apply lintegral_mono_ae
    filter_upwards [hpT,hm] with p hp' hm'
    have hs : 0 < p.1 := (NNReal.coe_nonneg r).trans_lt hp'.1
    have ht : p.1.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr hs,Real.toNNReal_le_iff_le_coe.mpr hp'.2⟩
    have heq (ω : Ω) : g ω p = k p * (u p.1.toNNReal ω p.2:ℝ≥0∞)^(a*γ) := by
      simp only [g,k,probe,Gaussian.integrand,onTime,indicator_of_mem ht,MildKernel.φ,
        Real.coe_toNNReal _ hs.le]
      rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le,
        Real.eNorm_of_nonneg (heatKernel_nonneg _ _),
        Real.eNorm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) γ),
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg,
        ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_mul,mul_comm γ]
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top)]
    exact mul_le_mul_of_nonneg_left hm' bot_le
  apply hbound.trans
  rw [lintegral_mul_const M hkm]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply le_of_eq
  have hrT' : (r:ℝ) < T := NNReal.coe_lt_coe.mpr hrT
  have hi : volume.restrict (Ioc (r:ℝ) (T:ℝ)) = volume.restrict (Ioo (r:ℝ) (T:ℝ)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  unfold η
  rw [hi,lintegral_prod _ hkm.aemeasurable]
  have hf : 0 ≤ factor a := by unfold factor; positivity
  calc
    _ = ∫⁻ s in Ioo (r:ℝ) (T:ℝ), ENNReal.ofReal (factor a) *
        ENNReal.ofReal (((T:ℝ)-s)^((1-a)/2)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← ENNReal.ofReal_mul hf]
      exact heat_slice ha (sub_pos.mpr hs.2) x
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
       lag_integral (by linarith : -1 < (1-a)/2) hrT',← ENNReal.ofReal_mul hf]
      congr 1
      unfold bracket
      rw [show (1-a)/2+1 = (3-a)/2 by ring]
      ring

end SHEClosed.Actual
#print axioms SHEClosed.Actual.terminal_tail_clock_bound
