import Unified.DotTakeover.G04Laplace.G04WeightedMeanL1R2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1400000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω} {B : Set Ω}
    {α j q K : ℝ} {t : ℝ≥0}

def zeroForwardRead (P : Measure Ω) (B : Set Ω) (u : Paths.Field Ω) (t : ℝ≥0)
    (g : ℝ → ℝ) (α j : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in B, ENNReal.ofReal (zeroLaplace (fun z => (u t z.1 z.2:ℝ)) g ω) *
    (∫⁻ x, ENNReal.ofReal ((g x)^α*(u t ω x:ℝ)^j) ∂volume) ∂P

theorem actualForwardRead_zeroLag (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hden : ∀ᵐ ω ∂P, (X t ω).toMeasure = Paths.densityMeasure (u t ω))
    (ν : FiniteMeasure ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g)
    (hgn : ∀ x, 0 ≤ g x) (hgp : Integrable (fun x => (g x)^α))
    (hν : ν.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hα : 1 ≤ α) (hj : 0 ≤ j) (hq : j < q) (hq1 : 1 ≤ q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => actualForwardRead P B X u α j (zeroLag n) t ν) atTop
      (𝓝 (zeroForwardRead P B u t g α j)) := by
  let U (z : Ω × ℝ) := (u t z.1 z.2:ℝ)
  let W (n : ℕ) (ω : Ω) := Real.exp (-pair (zeroLag n) (X t ω) ν)
  let w := zeroLaplace U g
  let Z (n : ℕ) := weightedMean P B (W n) U j
  let z := weightedMean P B w U j
  let A (n : ℕ) (x : ℝ) := (HeatStart.evolve ν (zeroLag n) x)^α
  let a (x : ℝ) := (g x)^α
  have hU := field_slice_meas hu t
  have hW (n : ℕ) : Measurable (W n) := fwd_weight_meas hX t (zeroLag n) ν
  have hw : Measurable w := zeroLaplace_meas U hU g hg
  have hWi (n : ℕ) (ω : Ω) : W n ω ∈ Icc (0:ℝ) 1 := fwd_weight_bounds t (zeroLag n) ν ω
  have hwi (ω : Ω) : w ω ∈ Icc (0:ℝ) 1 := zeroLaplace_bounds U g ω
  have hWlim := zeroLag_weight_of_density hX hu hden ν g hg hgi hgn hν hq1 hK hmom
  have hA (n : ℕ) : Integrable (A n) :=
    (heat_power_contraction hν hgn hg hgi hα (zeroLag_pos n) hgp).1
  have hAm (n : ℕ) : Measurable (A n) := ((Mild.evolve_bounded ν (zeroLag_pos n)).1.measurable).pow_const _
  have hZ (n : ℕ) : Measurable (Z n) := weightedMean_meas _ (hW n) U hU
  have hz : Measurable z := weightedMean_meas _ hw U hU
  have hZn (n : ℕ) : ∀ᵐ x ∂volume, Z n x ∈ Icc (0:ℝ) (1+K) :=
    hmom.mono fun x hx => weightedMean_bound _ (hWi n) U hU (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have hzn : ∀ᵐ x ∂volume, z x ∈ Icc (0:ℝ) (1+K) :=
    hmom.mono fun x hx => weightedMean_bound _ hwi U hU (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => Z n x) atTop (𝓝 (z x)) :=
    hmom.mono fun x hx => weightedMean_tendsto_L1 hW hw hWi hwi U hU (fun _ => NNReal.coe_nonneg _)
      hj hq hK x hx hWlim
  have hL1 := heat_power_L1_zeroLag hν hgn hg hgi hα hgp
  have ht := weighted_L1_mean_tendsto (K:=1+K) (by positivity) hA hgp
    (fun _ _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) (fun x => Real.rpow_nonneg (hgn x) _)
    hZ hz hZn hzn hlim hL1
  have he (n : ℕ) : actualForwardRead P B X u α j (zeroLag n) t ν =
      ENNReal.ofReal (∫ x, A n x*Z n x) :=
    forward_payoff_fubini _ (hW n) (hWi n) U hU (fun _ => NNReal.coe_nonneg _)
      (A n) (hAm n) (hA n) (fun _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hj hq hK hmom
  have he' : zeroForwardRead P B u t g α j = ENNReal.ofReal (∫ x, a x*z x) :=
    forward_payoff_fubini w hw hwi U hU (fun _ => NNReal.coe_nonneg _)
      a (hg.pow_const α) hgp (fun x => Real.rpow_nonneg (hgn x) _) hj hq hK hmom
  rw [he']
  simp_rw [he]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

theorem actualForwardRead_zeroLag_bound (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (ν : FiniteMeasure ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g)
    (hgn : ∀ x, 0 ≤ g x) (hgp : Integrable (fun x => (g x)^α))
    (hν : ν.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hα : 1 ≤ α) (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) (n : ℕ) :
    actualForwardRead P B X u α j (zeroLag n) t ν ≤ ENNReal.ofReal ((1+K)*(∫ x, (g x)^α)) := by
  let U (z : Ω × ℝ) := (u t z.1 z.2:ℝ)
  let W (ω : Ω) := Real.exp (-pair (zeroLag n) (X t ω) ν)
  let z := weightedMean P B W U j
  let A (x : ℝ) := (HeatStart.evolve ν (zeroLag n) x)^α
  have hU := field_slice_meas hu t
  have hW : Measurable W := fwd_weight_meas hX t (zeroLag n) ν
  have hWi (ω : Ω) : W ω ∈ Icc (0:ℝ) 1 := fwd_weight_bounds t (zeroLag n) ν ω
  have hA := heat_power_contraction hν hgn hg hgi hα (zeroLag_pos n) hgp
  have hAm : Measurable A := ((Mild.evolve_bounded ν (zeroLag_pos n)).1.measurable).pow_const _
  have hz : Measurable z := weightedMean_meas W hW U hU
  have hzn : ∀ᵐ x ∂volume, z x ∈ Icc (0:ℝ) (1+K) :=
    hmom.mono fun x hx => weightedMean_bound W hWi U hU (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have he : actualForwardRead P B X u α j (zeroLag n) t ν =
      ENNReal.ofReal (∫ x, A x*z x) :=
    forward_payoff_fubini W hW hWi U hU (fun _ => NNReal.coe_nonneg _)
      A hAm hA.1 (fun _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hj hq hK hmom
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hi : Integrable (fun x => A x*z x) := by
    apply (hA.1.const_mul (1+K)).mono' (hA.1.aestronglyMeasurable.mul hz.aestronglyMeasurable)
    filter_upwards [hzn] with x hx
    change ‖A x*z x‖ ≤ (1+K)*A x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hx.1),mul_comm (1+K)]
    exact mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)
  calc
    _ ≤ ∫ x, (1+K)*A x := by
      apply integral_mono_ae hi (hA.1.const_mul _)
      filter_upwards [hzn] with x hx
      rw [mul_comm (1+K)]
      exact mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)
    _ = (1+K)*(∫ x, A x) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hA.2 (by positivity)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actualForwardRead_zeroLag
#print axioms G04.Dual.Grid.actualForwardRead_zeroLag_bound
