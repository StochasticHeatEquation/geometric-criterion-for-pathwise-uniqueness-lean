import Unified.Local16.MassTimeRate

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem heat_pair_meas {r : ℝ} (hr : 0 < r) :
    Measurable (fun ν : FiniteMeasure ℝ => pair ν (heatKernel r)) := by
  have hm := (continuous_heatKernel hr).measurable
  have hi := (Measure.measurable_lintegral hm.ennreal_ofReal).comp
    (show Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) from measurable_subtypeVal)
  convert hi.ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => heatKernel_nonneg r x)
    hm.aestronglyMeasurable

theorem JumpTilt.heat_expect [F.IsRightContinuous] (j : JumpTilt c D μ X u l I Z Q)
    (sol : LocalSolution D c.γ μ X u) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) :
    let Y := fun ω => pair (X T ω) (heatKernel (d/2 - T))
    Integrable Y (Q T) ∧ (∫ ω, Y ω ∂Q T) ≤ Real.exp (supA c.A) * pair μ (heatKernel (d/2)) := by
  intro Y
  have : IsProbabilityMeasure (Q T) := j.probability T
  obtain ⟨B,hB⟩ := c.massBack_regular hd hT hδ.le
  obtain ⟨W,ha,_,hc,he,_⟩ := j.time_weak sol hB
  let H := testInput c.γ u (Mild.onTime T (c.massBack d))
  have hn (ω s x) : 0 ≤ H ω s x := by
    have hm : 0 ≤ Mild.onTime T (c.massBack d) (s,x) := by
      unfold Mild.onTime
      apply indicator_nonneg
      exact fun t _ => mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg _ _)
    exact mul_nonneg hm (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have hf := j.probe_clock_finite sol (c.massBack_probe d) hd hT hδ.le
    (le_refl (∫ z, heatKernel d z ∂μ.toMeasure))
  obtain ⟨hi,hz⟩ := j.noise_center sol (test_pred sol.paths.predictable c.γ hB.good.1)
    hn ((ha T).mono (F.le T) le_rfl) hc hf
  have ht : c.massBack d T = heatKernel (d/2 - T) := by
    funext x
    simp [massBack,massTime,phase,hδ,c.duration.ne',MildKernel.φ,heatKernel_neg]
  have h₀ : pair μ (c.massBack d 0) = Real.exp (supA c.A) * pair μ (heatKernel (d/2)) := by
    simp [pair,massBack,massTime,phase,MildKernel.φ,heatKernel_neg,integral_const_mul]
  let M := Real.exp (supA c.A) * pair μ (heatKernel (d/2))
  have hle : ∀ᵐ ω ∂Q T, Y ω ≤ M + W T ω := by
    filter_upwards [he,(j.equivalent T _).mpr (Mild.current_pair sol.paths T)] with ω hw hp
    have hr : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
        c.testedRate X u (c.massBack d) (c.massBackDt d) ω s ≤ 0 := by
      filter_upwards [hp,ae_restrict_mem measurableSet_Ioc] with s hs hs'
      rw [← (c.massTimeRate_pair hd hT hδ.le sol.paths.predictable ω hs' hs).2]
      exact integral_nonpos (c.massTimeRate_nonpos d s _)
    have hw' := hw.2
    rw [ht,h₀] at hw'
    unfold Y M
    rw [hw']
    exact add_le_add (add_le_of_nonpos_right (integral_nonpos_of_ae hr)) le_rfl
  have hm : Measurable Y := (heat_pair_meas (by linarith : 0 < d/2 - T)).comp
    ((sol.paths.adapted T).mono (F.le T) le_rfl)
  have hI : Integrable Y (Q T) := ((integrable_const M).add hi).mono' hm.aestronglyMeasurable
    (hle.mono fun ω hω => by
      rw [Real.norm_of_nonneg (show 0 ≤ Y ω from integral_nonneg (heatKernel_nonneg _))]
      exact hω)
  refine ⟨hI,(integral_mono_ae hI ((integrable_const M).add hi) hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const M) hi,hz,integral_const,probReal_univ,one_smul,add_zero]

end Unified.Local16.Control
