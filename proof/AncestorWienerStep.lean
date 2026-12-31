import Unified.Local16.HeatBorel
import Unified.Theory07.Wiener
import ExteriorCost

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

/-- Canonical Wiener coordinates give exactly the Borel heat transition,
including zero elapsed time. -/
theorem endpoint (t : ℝ≥0) (x : ℝ) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    heatBorel (t:ℝ) q x = ∫⁻ w, q (x + w t) ∂Wiener := by
  have hm : (gaussianReal 0 1).map (fun z => Real.sqrt (t:ℝ) * z) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  have hs : Measurable (fun z : ℝ => q (x+z)) := hq.comp (measurable_const.add measurable_id)
  have hw : Measurable (coord t) := ContinuousMap.measurable_eval _
  have e := lintegral_map (μ:=Wiener) hs hw
  rw [(Wiener_brownian.hasLaw_eval t).map_eq, ← hm, lintegral_map hs (by fun_prop)] at e
  unfold heatBorel
  refine Eq.trans ?_ e
  exact lintegral_congr fun z => congrArg q (add_comm _ _)

/-- Past restriction and the future increment have the exact product law.
The history E is invariant under stopping at T. -/
theorem split_heat (T d : ℝ≥0) (x : ℝ)
    {E : Set PathR} (he : MeasurableSet E) (hp : ∀ w, past T w ∈ E ↔ w ∈ E)
    {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ w, E.indicator (fun w => heatBorel (d:ℝ) q (x + w T)) w ∂Wiener) =
    ∫⁻ w, E.indicator (fun w => q (x + w (T+d))) w ∂Wiener := by
  let F : PathR × PathR → ℝ≥0∞ :=
    (Prod.fst ⁻¹' E).indicator (fun p : PathR × PathR => q (x + p.1 T + p.2 d))
  have hf : Measurable F := by
    apply Measurable.indicator _ (he.preimage measurable_fst)
    exact hq.comp ((measurable_const.add ((ContinuousMap.measurable_eval T).comp measurable_fst)).add
      ((ContinuousMap.measurable_eval d).comp measurable_snd))
  have hm : Measurable (fun w => (past T w,future T w)) :=
    (past_meas T).prodMk (future_meas T)
  have e := lintegral_map (μ:=Wiener) hf hm
  rw [split_paths Wiener_brownian T, lintegral_prod F hf.aemeasurable,
    lintegral_map (hf.lintegral_prod_right' (ν:=Wiener)) (past_meas T)] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply lintegral_congr
    intro w
    by_cases hw : w ∈ E
    · have h := (hp w).mpr hw
      rw [indicator_of_mem hw,endpoint d _ hq]
      apply lintegral_congr
      intro v
      unfold F
      rw [indicator_of_mem (show (past T w,v) ∈ Prod.fst ⁻¹' E from h)]
      simp [past]
    · have h := mt (hp w).mp hw
      simp [F,hw,h]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ E
  · have h := (hp w).mpr hw
    rw [indicator_of_mem hw]
    change (Prod.fst ⁻¹' E).indicator (fun p : PathR × PathR => q (x + p.1 T + p.2 d)) (past T w, future T w) = _
    rw [indicator_of_mem (show (past T w, future T w) ∈ Prod.fst ⁻¹' E from h)]
    apply congrArg q
    change x + w (min T T) + (w (T+d) - w T) = _
    rw [min_self]
    ring
  · have h := mt (hp w).mp hw
    simp [F,hw,h]

end Unified.AncestorWiener
