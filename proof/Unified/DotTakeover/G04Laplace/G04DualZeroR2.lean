import Unified.DotTakeover.G04Laplace.G04VaryingPayoffR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω} {B : Set Ω}
    {b : Branch} {ε q K : ℝ} {t : ℝ≥0}

def zeroDualRead (P : Measure Ω) (B : Set Ω) (u : Paths.Field Ω) (t : ℝ≥0)
    (g : ℝ → ℝ) (b : Branch) (ε x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in B, ENNReal.ofReal (zeroLaplace (fun z => (u t z.1 z.2:ℝ)) g ω) *
    ENNReal.ofReal (b.symbol ε (u t ω x:ℝ)) ∂P

theorem actualDualRead_zeroLag (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hden : ∀ᵐ ω ∂P, (X t ω).toMeasure = Paths.densityMeasure (u t ω))
    (ν : FiniteMeasure ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g)
    (hgn : ∀ x, 0 ≤ g x) (hν : ν.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (he : 0 < ε) (hj : 0 ≤ b.index) (hq : b.index < q) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hK : 0 ≤ K)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K)
    (x : ℝ) (hmomx : (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K)
    (hsm : ∀ n, (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) (zeroLag n) x)^q ∂P) ≤ ENNReal.ofReal K)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => HeatStart.evolve (X t ω) (zeroLag n) x) atTop (𝓝 (u t ω x:ℝ))) :
    Tendsto (fun n => ∫⁻ ω in B, laplacePair (zeroLag n) ν (X t ω) *
      ENNReal.ofReal (b.symbol ε (HeatStart.evolve (X t ω) (zeroLag n) x)) ∂P) atTop
      (𝓝 (zeroDualRead P B u t g b ε x)) := by
  let U (z : Ω × ℝ) := (u t z.1 z.2:ℝ)
  let W (n : ℕ) (ω : Ω) := Real.exp (-pair (zeroLag n) (X t ω) ν)
  let w := zeroLaplace U g
  let Z (n : ℕ) (ω : Ω) := HeatStart.evolve (X t ω) (zeroLag n) x
  let Y (ω : Ω) := (u t ω x:ℝ)
  let f (n : ℕ) (ω : Ω) := b.symbol ε (Z n ω)
  let f₀ (ω : Ω) := b.symbol ε (Y ω)
  have hU := field_slice_meas hu t
  have hW (n : ℕ) : Measurable (W n) := fwd_weight_meas hX t (zeroLag n) ν
  have hw : Measurable w := zeroLaplace_meas U hU g hg
  have hWi (n : ℕ) (ω : Ω) : W n ω ∈ Icc (0:ℝ) 1 := fwd_weight_bounds t (zeroLag n) ν ω
  have hwi (ω : Ω) : w ω ∈ Icc (0:ℝ) 1 := zeroLaplace_bounds U g ω
  have hWlim := zeroLag_weight_of_density hX hu hden ν g hg hgi hgn hν hq1 hK hmom
  have hZ (n : ℕ) : Measurable (Z n) :=
    Absorption.joint_heat.comp (((hX t).mono (F.le t) le_rfl).prodMk (measurable_const.prodMk measurable_const))
  have hY : Measurable Y := hU.comp measurable_prodMk_right
  have hZn (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := HeatStart.nonneg _ _ _
  have hYn (ω : Ω) : 0 ≤ Y ω := NNReal.coe_nonneg _
  have hf (n : ℕ) : Measurable (f n) := by
    have hm := (symbol_clipped_meas b he).comp (hZ n)
    have he : (fun x => b.symbol ε (max x 0)) ∘ Z n = f n := by
      funext ω
      change b.symbol ε (max (Z n ω) 0) = b.symbol ε (Z n ω)
      rw [max_eq_left (hZn n ω)]
    exact he ▸ hm
  have hf₀ : Measurable f₀ := by
    have hm := (symbol_clipped_meas b he).comp hY
    have he : (fun x => b.symbol ε (max x 0)) ∘ Y = f₀ := by
      funext ω
      change b.symbol ε (max (Y ω) 0) = b.symbol ε (Y ω)
      rw [max_eq_left (hYn ω)]
    exact he ▸ hm
  have hfn (n : ℕ) (ω : Ω) : 0 ≤ f n ω := Weights.symbol_nonneg b ε (hZn n ω)
  have hf₀n (ω : Ω) : 0 ≤ f₀ ω := Weights.symbol_nonneg b ε (hYn ω)
  have hle (n : ℕ) (ω : Ω) : f n ω ≤ (Z n ω)^b.index := sub_nonneg.mp (b.gap he hq hq2 (hZn n ω)).1
  have hle' (ω : Ω) : f₀ ω ≤ (Y ω)^b.index := sub_nonneg.mp (b.gap he hq hq2 (hYn ω)).1
  have hsm' (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Z n ω^q) ∂P) ≤ ENNReal.ofReal K := by
    simpa only [Z,← ENNReal.ofReal_rpow_of_nonneg (HeatStart.nonneg _ _ _) (hj.trans hq.le)] using hsm n
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω)) := by
    filter_upwards [hlim] with ω hω
    have hh := (symbol_clipped_cont b he).continuousAt.tendsto.comp hω
    change Tendsto (fun n => b.symbol ε (max (HeatStart.evolve (X t ω) (zeroLag n) x) 0)) atTop
      (𝓝 (b.symbol ε (max (u t ω x:ℝ) 0))) at hh
    simpa only [max_eq_left (HeatStart.nonneg _ _ _),max_eq_left (NNReal.coe_nonneg _),f,f₀,Z,Y] using hh
  have ht := weighted_varying_payoff_tendsto (B:=B) hj hq hK hW hw hWi hwi hWlim
    hf hf₀ hZ hY hfn hf₀n hZn hYn hle hle' hsm' hmomx hlim'
  have heq (n : ℕ) : (∫⁻ ω in B, laplacePair (zeroLag n) ν (X t ω) *
      ENNReal.ofReal (b.symbol ε (HeatStart.evolve (X t ω) (zeroLag n) x)) ∂P) =
      ∫⁻ ω in B, ENNReal.ofReal (W n ω*f n ω) ∂P := by
    apply lintegral_congr
    intro ω
    rw [laplacePair_symm (zeroLag_pos n),laplacePair]
    exact (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  have heq' : zeroDualRead P B u t g b ε x = ∫⁻ ω in B, ENNReal.ofReal (w ω*f₀ ω) ∂P := by
    unfold zeroDualRead
    apply lintegral_congr
    intro ω
    exact (ENNReal.ofReal_mul (zeroLaplace_bounds U g ω).1).symm
  simpa only [heq,heq'] using ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actualDualRead_zeroLag
