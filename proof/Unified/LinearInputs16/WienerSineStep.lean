import Unified.LinearInputs16.WienerSine

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Theory10
open Unified.Theory07.Killing (future past_meas future_meas Wiener_split)

local notation "wpast" => Unified.Theory07.Killing.past

theorem live_past (V : Window) (s : ℝ≥0) (x : ℝ) (w : Traj) :
    wpast s w ∈ V.live ((s:ℝ),x) ↔ w ∈ V.live ((s:ℝ),x) := by
  simp only [Window.live_iff,Real.toNNReal_coe]
  constructor <;> intro h r hr
  · have hh := h r hr
    change x + w (min r s) ∈ V.V at hh
    simpa only [min_eq_left hr] using hh
  · change x+w (min r s) ∈ V.V
    rw [min_eq_left hr]
    exact h r hr

theorem sine_live_step (V : Window) (s t : ℝ≥0) (x k : ℝ) :
    (∫ w : Traj in V.live ((s:ℝ),x), Real.sin (k*(x+w (s+t))) ∂canonicalWiener) =
      Real.exp (-(t:ℝ)*k^2/2) *
        ∫ w : Traj in V.live ((s:ℝ),x), Real.sin (k*(x+w s)) ∂canonicalWiener := by
  classical
  let A := V.live ((s:ℝ),x)
  let f : Traj × Traj → ℝ :=
    (Prod.fst ⁻¹' A).indicator (fun z => Real.sin (k*(x+z.1 s+z.2 t)))
  have hA : MeasurableSet A := V.live_meas _
  have hF : Measurable f := by
    apply Measurable.indicator _ (measurable_fst hA)
    exact Real.continuous_sin.measurable.comp (measurable_const.mul
      ((measurable_const.add ((ContinuousMap.measurable_eval s).comp measurable_fst)).add
       ((ContinuousMap.measurable_eval t).comp measurable_snd)))
  have hI : Integrable f ((canonicalWiener.map (wpast s)).prod canonicalWiener) := by
    have : IsProbabilityMeasure (canonicalWiener.map (wpast s)) :=
      ⟨by rw [Measure.map_apply (past_meas s) MeasurableSet.univ]; simp⟩
    refine (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    unfold f
    rw [indicator_apply]
    split
    · exact Real.abs_sin_le_one _
    · simp
  have hFmap := (past_meas s).prodMk (future_meas s)
  have hmap := integral_map (μ:=canonicalWiener) hFmap.aemeasurable hF.aestronglyMeasurable
  rw [Wiener_split,integral_prod _ hI] at hmap
  have hR (w : Traj) :
      (∫ z : Traj, f (w,z) ∂canonicalWiener) =
       A.indicator (fun w : Traj => Real.exp (-(t:ℝ)*k^2/2) * Real.sin (k*(x+w s))) w := by
    by_cases hw : w ∈ A
    · have he (z : Traj) : f (w,z) = Real.sin (k*((x+w s)+z t)) := by
        unfold f
        rw [indicator_of_mem (show (w,z) ∈ Prod.fst ⁻¹' A from hw)]
      simp only [he,indicator_of_mem hw,wiener_sine]
    · have he (z : Traj) : f (w,z) = 0 := by
        unfold f
        rw [indicator_of_notMem (show (w,z) ∉ Prod.fst ⁻¹' A from hw)]
      simp [he,indicator_of_notMem hw]
  simp only [hR] at hmap
  have hm : Measurable (A.indicator (fun w : Traj => Real.exp (-(t:ℝ)*k^2/2) * Real.sin (k*(x+w s)))) :=
    (measurable_const.mul (Real.continuous_sin.measurable.comp
      (measurable_const.mul (measurable_const.add (ContinuousMap.measurable_eval s))))).indicator hA
  rw [integral_map (past_meas s).aemeasurable hm.aestronglyMeasurable] at hmap
  have hL (w : Traj) :
      f (wpast s w,future s w) = A.indicator (fun w : Traj => Real.sin (k*(x+w (s+t)))) w := by
    unfold f
    by_cases hw : w ∈ A
    · rw [indicator_of_mem (show (wpast s w,future s w) ∈ Prod.fst ⁻¹' A from (live_past V s x w).mpr hw),indicator_of_mem hw]
      congr 2
      change x+w (min s s)+(w (s+t)-w s) = _
      rw [min_self]
      ring
    · rw [indicator_of_notMem (show (wpast s w,future s w) ∉ Prod.fst ⁻¹' A from fun h => hw ((live_past V s x w).mp h)),indicator_of_notMem hw]
  have hP (w : Traj) :
      A.indicator (fun w : Traj => Real.exp (-(t:ℝ)*k^2/2) * Real.sin (k*(x+w s))) (wpast s w) =
      A.indicator (fun w : Traj => Real.exp (-(t:ℝ)*k^2/2) * Real.sin (k*(x+w s))) w := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem ((live_past V s x w).mpr hw),indicator_of_mem hw]
      change Real.exp _ * Real.sin (k*(x+w (min s s))) = _
      rw [min_self]
    · rw [indicator_of_notMem (fun h => hw ((live_past V s x w).mp h)),indicator_of_notMem hw]
  simp only [hL,hP,integral_indicator hA,integral_const_mul] at hmap
  exact hmap.symm

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.sine_live_step
