import Unified.Laplace30.Line34Fixed
import Unified.Theory12.Frame

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem unweight_square (hη : 0 < η) (h : Weighted P F T η f) :
    MemLp (fun z : Ω × ℝ × ℝ => slice f z.1 z.2) 2 (P.prod (Clock.spaceTime T)) := by
  let : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (fun z : Ω × ℝ × ℝ => slice f z.1 z.2) :=
    Tail.Pred.meas (H:=f) h.1
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun ω => cost_lower T (slice f ω) hη) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (energy_fin h.2)).lt_top

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem frame_mem (hη : 0 < η) (h : Weighted P F T η f) :
    MemLp (frame T f) 2 (planeNoise P) := by
  have hm : Measurable (frame T f) := (window_pred T h.1).measurable_zeroExtend
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply ((scatter_preserves P).integrable_comp_emb (Scatter Ω).measurableEmbedding).mp
  have hs := (unweight_square hη h).integrable_sq
  rw [ClockRoot.strip_eq] at hs
  let U : Set (Ω × ℝ × ℝ) := univ ×ˢ ClockRoot.strip T
  have he : P.prod (volume.restrict (ClockRoot.strip T)) =
      (P.prod (volume : Measure (ℝ × ℝ))).restrict U := by
    simpa [U] using (Measure.prod_restrict (μ:=P) (ν:=(volume : Measure (ℝ × ℝ)))
      univ (ClockRoot.strip T))
  rw [he] at hs
  have hU : MeasurableSet U :=
    MeasurableSet.univ.prod (measurableSet_Ioo.prod MeasurableSet.univ)
  have h' := (integrable_indicator_iff hU).mpr hs
  refine (Measure.measurePreserving_swap.integrable_comp_of_integrable h').congr ?_
  filter_upwards with z
  change U.indicator (fun w => (slice f w.1 w.2)^2) (z.2,z.1) =
    frame T f (z.1.1,z.2,z.1.2)^2
  by_cases hz : z.1.1 ∈ Ioo (0:ℝ) (T:ℝ) <;>
    simp [U,ClockRoot.strip,frame_value,slice,hz]

end Unified.Laplace30.DualOrder.Line34
end
