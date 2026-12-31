import TriHeatWeighted
import TriWhiteRows

/-! Weighted solutions on the prescribed stochastic basis have the actual
product-measure second moment needed for the lattice limit. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
namespace SHEUnified.TriHeat.White
open Unified
open Unified.Theory12
open Unified.Theory12.DC30
open Unified.Local20.DC30 (probe probe_eq mean patch patch_before probe_meas probe_limit mean_rows)
open Unified.Local20.Past (Plane)
set_option maxHeartbeats 1400000
open Unified.Group16Stop
open Unified.Couple.Lip (slice)
open Unified.LinearInputs16 (cost cost_lower)
open Unified.Theory10 (Multiplier freeHeat drive)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}
    {c f : ScalarField Ω} {S : ℝ≥0} {η K : ℝ} {D : Set ℝ}
    {ν : FiniteMeasure ℝ}

def factor (c : ScalarField Ω) (z : ℝ × Ω × ℝ) :=
  Real.sqrt 2 * c z.1.toNNReal z.2.1 z.2.2

theorem factor_pred (hc : PredictableField F c) :
    PredictableField F (liftPlane (factor c)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField liftPlane factor
  simp only [Real.toNNReal_coe]
  exact measurable_const.mul hc

theorem factor_meas (hc : PredictableField F c) : Measurable (factor c) := by
  have hm := Tail.Pred.meas (H := c) hc
  exact measurable_const.mul (hm.comp (show Measurable (fun z : ℝ × Ω × ℝ =>
    (z.2.1,z.1,z.2.2)) from measurable_snd.fst.prodMk
      (measurable_fst.prodMk measurable_snd.snd)))

theorem factor_bound (hc : Multiplier F D c K) (z : ℝ × Ω × ℝ) :
    |factor c z| ≤ Real.sqrt 2 * K := by
  rw [factor,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hc.bound _ _ _) (Real.sqrt_nonneg _)

theorem weighted_mul (hf : Weighted P F S η f) (hc : Multiplier F D c K) :
    Weighted P F S η (c * f) := by
  have hp : PredictableField F (c * f) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.mul hc.pred hf.1
  refine ⟨hp,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2)
    (norm_le_of_field (l:=K) hp hf.1 ?_)⟩
  intro t ω y
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc.bound t ω y) (norm_nonneg _)

theorem frame_mem (hf : Weighted P F S η f) (hη : 0 < η) :
    MemLp (frame S f) 2 (planeNoise P) := by
  have hm : Measurable (frame S f) := (window_pred S hf.1).measurable_zeroExtend
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  let h : MeasurePreserving (fun z : Ω × Plane => (z.2.1,z.1,z.2.2))
      (P.prod volume) (planeNoise P) :=
    (scatter_preserves P).comp Measure.measurePreserving_swap
  have he := hm.eNorm.pow_const (2:ℕ)
  have hg : Measurable (fun z : Ω × Plane => ‖frame S f (z.2.1,z.1,z.2.2)‖ₑ ^ 2) :=
    he.comp h.measurable
  rw [← h.lintegral_comp he,lintegral_prod _ hg.aemeasurable]
  apply lt_top_iff_ne_top.mpr
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (show ENNReal.ofReal (Real.exp (η*S)) ≠ ∞ from ENNReal.ofReal_ne_top) (energy_fin hf.2)) ?_
  rw [LinearInputs16.energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => le_trans ?_ (cost_lower S (slice f ω) hη)
  rw [clock_slab,← lintegral_indicator (show MeasurableSet (slab S) from
    measurableSet_Ioo.prod MeasurableSet.univ)]
  refine lintegral_mono fun p => ?_
  change ‖frame S f (p.1,ω,p.2)‖ₑ ^ 2 ≤ _
  by_cases hp : p ∈ slab S
  · rw [indicator_of_mem hp,frame_slice f ω p hp]
  · have ht : p.1 ∉ Ioo (0:ℝ) S := fun hu => hp ⟨hu,mem_univ _⟩
    simp only [indicator_of_notMem hp,frame_value,ite_eq_right ht,eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),le_refl]

end SHEUnified.TriHeat.White
end
#check @SHEUnified.TriHeat.White.factor_pred
#print axioms SHEUnified.TriHeat.White.factor_pred
#check @SHEUnified.TriHeat.White.factor_meas
#print axioms SHEUnified.TriHeat.White.factor_meas
#check @SHEUnified.TriHeat.White.factor_bound
#print axioms SHEUnified.TriHeat.White.factor_bound
#check @SHEUnified.TriHeat.White.weighted_mul
#print axioms SHEUnified.TriHeat.White.weighted_mul
#check @SHEUnified.TriHeat.White.frame_mem
#print axioms SHEUnified.TriHeat.White.frame_mem
