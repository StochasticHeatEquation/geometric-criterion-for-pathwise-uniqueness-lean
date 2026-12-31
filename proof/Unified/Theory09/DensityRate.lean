import Unified.Theory09.WindowRule

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def densitySlot (u : Paths.Field Ω) (w : ℝ → ℝ) (b l : ℝ) (p : Ω × ℝ) :=
  leftSquare u (gapPair (ordinary w b l) b (cuspValue l)) p +
  leftSquare u (gapPair (mixed w b) b (cuspSlope l)) p

def densityDrift (u : Paths.Field Ω) (γ h k x c l : ℝ) (p : Ω × ℝ) :=
  let d := Real.sqrt (c/h)
  let w := weight h k x
  (1/2:ℝ) * (densitySlot u w d l p + densitySlot u w (-d) l p) +
    (-2*l*(c/h)) * shapeDiagonal u d x w p +
    2 * ∫ y, (w y)^2 * rate u (2*γ) (p,y)

theorem densitySlot_meas (hu : Paths.PredictableField F.predictable u) (hh : 0 < h)
    (k x b l : ℝ) : Measurable (densitySlot u (weight h k x) b l) := by
  obtain ⟨_,_,_,_,ho,hm⟩ := jet_bounds hh k x b l
  apply Measurable.add
  · apply leftSquare_meas hu
    exact ho.1.mul ((show Measurable (cuspValue l) by unfold cuspValue; fun_prop).comp
      (measurable_const.mul (measurable_fst.sub measurable_snd)))
  · apply leftSquare_meas hu
    exact hm.1.mul ((show Measurable (cuspSlope l) by unfold cuspSlope; fun_prop).comp
      (measurable_const.mul (measurable_fst.sub measurable_snd)))

theorem densityDrift_meas (hu : Paths.PredictableField F.predictable u) (hh : 0 < h)
    (γ k x c l : ℝ) : Measurable (densityDrift u γ h k x c l) := by
  let w := weight h k x
  let d := Real.sqrt (c/h)
  have hw : Measurable w := weight_measurable hh k x
  have hz := weightedMass_measurable hu hw
  have hy := measurable_leftField hu
  have hd : Measurable (fun p : (Ω × ℝ) × ℝ => x + d⁻¹*p.2) :=
    measurable_const.add (measurable_const.mul measurable_snd)
  have hN : Measurable (fun p : (Ω × ℝ) × ℝ =>
      normalized d x (weightedMass u w p.1) w (leftField u p.1) p.2) :=
    (measurable_const.mul (hz.comp measurable_fst)).inv.mul
      ((hw.comp hd).mul (hy.comp (measurable_fst.prodMk hd)))
  have hD : Measurable (shapeDiagonal u d x w) :=
    (hz.pow_const 2).mul
      (((hN.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable)
  have hA : Measurable (fun p : (Ω × ℝ) × ℝ => (w p.2)^2 * rate u (2*γ) p) :=
    ((hw.comp measurable_snd).pow_const 2).mul (hy.pow_const _)
  exact ((measurable_const.mul ((densitySlot_meas hu hh k x d l).add
    (densitySlot_meas hu hh k x (-d) l))).add (measurable_const.mul hD)).add
    (measurable_const.mul (hA.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable)

omit [IsProbabilityMeasure P] in
theorem densitySlot_ae (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (k x b : ℝ) (hl : 0 ≤ l) :
    regularSlot X (weight h k x) b l =ᵐ[stopped P σ] densitySlot u (weight h k x) b l := by
  obtain ⟨_,_,_,_,ho,hm⟩ := jet_bounds hh k x b l
  have hv (r : ℝ) : |cuspValue l r| ≤ 1 := by
    rw [cuspValue,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _)
  have hg (r : ℝ) : |cuspSlope l r| ≤ l := by
    by_cases hr : r = 0
    · simpa [cuspSlope,hr] using hl
    rw [cuspSlope,abs_div,div_le_iff₀ (abs_pos.mpr hr),abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hl,abs_abs]
    exact mul_le_of_le_one_right (by positivity) (hv r)
  exact (stopped_pairs H σ (gap_bounded ho b (by unfold cuspValue; fun_prop) hv)).add
    (stopped_pairs H σ (gap_bounded hm b (by unfold cuspSlope; fun_prop) hg))

omit [IsProbabilityMeasure P] in
theorem densityDrift_ae (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (γ k x c : ℝ) (hl : 0 ≤ l) :
    shapeDrift X u γ h k x c l =ᵐ[stopped P σ] densityDrift u γ h k x c l := by
  filter_upwards [densitySlot_ae H σ hh k x (Real.sqrt (c/h)) hl,
    densitySlot_ae H σ hh k x (-Real.sqrt (c/h)) hl] with p hp hq
  simp only [shapeDrift,regularHeat,densityDrift,hp,hq]

end Unified.Theory09
