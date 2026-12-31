import Unified.Local17.PhysicalKernel
import CMProfileLoss
import ShortOriginalV8

/-! Identification of the physical loss with the zoomed backward
heat oscillation at the terminal time. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}


theorem scaled_heat {l : ℝ} (hl : 0 < l) (hd : 0 < d)
    (k x : ℝ) (ν : FiniteMeasure ℝ) :
    HeatStart.evolve (Local17.Physical.focus l k x ν) d 0 =
      HeatStart.evolve ν (l*d) x / l^k := by
  have ht := mul_pos hl hd
  have scale (y : ℝ) : heatKernel d (0-(y-x)/Real.sqrt l) =
      Real.sqrt l * heatKernel (l*d) (x-y) := by
    rw [show 0-(y-x)/Real.sqrt l = (x-y)/Real.sqrt l by ring,
      heatKernel,ite_eq_left hd,heatKernel,ite_eq_left ht,div_pow,
      Real.sq_sqrt hl.le,show 2*Real.pi*(l*d) = l*(2*Real.pi*d) by ring,
      Real.sqrt_mul hl.le,mul_inv_rev,
      show -((x-y)^2/l)/(2*d) = -(x-y)^2/(2*(l*d)) by ring]
    have hp := (Real.sqrt_pos.mpr hl).ne'
    field_simp
  change (∫ z, heatKernel d (0-z) ∂(ENNReal.ofReal (l ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-x)/Real.sqrt l))) = _
  have me : Measurable (fun z => heatKernel d (0-z)) :=
    (continuous_heatKernel hd).measurable.comp (measurable_const.sub measurable_id)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop) me.aestronglyMeasurable]
  simp_rw [scale,integral_const_mul]
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hl,sub_add_cancel,Real.rpow_neg hl.le,
    div_eq_mul_inv,mul_comm]
  rfl

theorem loss_under_peak {l b : ℝ} (hl : 0 < l) (hq : 0 < q)
    (_hδ : 0 < δ) (he : b = l*δ)
    (μ ν : FiniteMeasure ℝ) (Y : ℝ≥0 → FiniteMeasure ℝ)
    (hy : Y δ = Local17.Physical.focus l k x ν) :
    ENNReal.ofReal (relativeHeat x k l b μ ν ^ q) ≤
    normedPeak δ (127+(δ:ℝ)) 0 (Local17.Physical.focus l k x μ) Y ^ q := by
  let D := 127+(δ:ℝ)
  let z := Local17.Physical.focus l k x μ
  have h0 : 0 < D := by unfold D; positivity
  have e₁ : HeatStart.evolve z D 0 = probe x k l b μ := by
    rw [scaled_heat hl h0,probe,he,show l*D = 127*l+l*δ by unfold D; ring]
  have e₂ : HeatStart.evolve (Y δ) (D-δ) 0 = probe x k l 0 ν := by
    rw [hy,show D-δ = 127 by unfold D; ring,scaled_heat hl (by norm_num : (0:ℝ)<127),
      probe,add_zero,mul_comm l 127]
  have hp : 0 ≤ probe x k l b μ := e₁ ▸ HeatStart.nonneg z D 0
  have hnn : 0 ≤ relativeHeat x k l b μ ν := div_nonneg (abs_nonneg _) (by positivity)
  rw [← ENNReal.ofReal_rpow_of_nonneg hnn hq.le]
  apply ENNReal.rpow_le_rpow _ hq.le
  have hu : ‖HeatStart.evolve (Y δ) (D-δ) 0 - HeatStart.evolve z D 0‖ₑ ≤
      oscillation δ D 0 z Y :=
    le_iSup_of_le δ (le_iSup_of_le le_rfl le_rfl)
  rw [e₁,e₂,Real.eNorm_eq_ofReal_abs] at hu
  change ENNReal.ofReal (|probe x k l 0 ν - probe x k l b μ|/(1+probe x k l b μ)) ≤
    oscillation δ D 0 z Y / (1+ENNReal.ofReal (HeatStart.evolve z D 0))
  rw [e₁,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_add zero_le_one hp,
    ENNReal.ofReal_one]
  exact ENNReal.div_le_div_right hu _

end DotCM.Mix
#check @DotCM.Mix.scaled_heat
#print axioms DotCM.Mix.scaled_heat
#check @DotCM.Mix.loss_under_peak
#print axioms DotCM.Mix.loss_under_peak
