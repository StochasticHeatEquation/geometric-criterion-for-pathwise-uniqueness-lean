import Unified.DotTakeover.G04Laplace.G04ForwardProfileR3
import Unified.DotTakeover.G04Laplace.G04WeightedMeanR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω} {B : Set Ω}
    {α j q K L h : ℝ}

def actualForwardRead (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (α j δ : ℝ) (t : ℝ≥0) (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in B, laplacePair δ (X t ω) ν * physicalRate α j u ν δ t ω ∂P

theorem field_slice_meas (hu : Paths.PredictableField F.predictable u) (t : ℝ≥0) :
    Measurable (fun z : Ω × ℝ => (u t z.1 z.2:ℝ)) := by
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact measurable_coe_nnreal_real.comp (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

theorem fwd_weight_meas (hX : Adapted F X) (t : ℝ≥0) (δ : ℝ) (ν : FiniteMeasure ℝ) :
    Measurable (fun ω => Real.exp (-pair δ (X t ω) ν)) :=
  (pair_joint_meas.comp (measurable_const.prodMk (((hX _).mono (F.le _) le_rfl).prodMk measurable_const))).neg.exp

theorem fwd_weight_bounds (t : ℝ≥0) (δ : ℝ) (ν : FiniteMeasure ℝ) (ω : Ω) :
    Real.exp (-pair δ (X t ω) ν) ∈ Icc (0:ℝ) 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pair_nonneg _ _ _))⟩

theorem fwd_weight_tendsto (t : ℝ≥0) {δ : ℕ → ℝ} {ν : ℕ → FiniteMeasure ℝ}
    {ν₀ : FiniteMeasure ℝ} (hh : 0 < h) (hδ : Tendsto δ atTop (𝓝 h))
    (hν : Tendsto ν atTop (𝓝 ν₀)) (ω : Ω) :
    Tendsto (fun n => Real.exp (-pair (δ n) (X t ω) (ν n))) atTop
      (𝓝 (Real.exp (-pair h (X t ω) ν₀))) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    (pair_tendsto hh hδ (tendsto_const_nhds (x:=X t ω)) hν).neg

theorem actualForwardRead_fubini (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hh : 0 < h) {δ : ℝ} (hd : h ≤ δ) (hL : 0 ≤ L) (hα : 1 ≤ α)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (t : ℝ≥0) (ν : FiniteMeasure ℝ)
    (hcap : mass ν ≤ L)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    actualForwardRead P B X u α j δ t ν =
      ENNReal.ofReal (∫ x, (HeatStart.evolve ν δ x)^α *
        weightedMean P B (fun ω => Real.exp (-pair δ (X t ω) ν)) (fun z => (u t z.1 z.2:ℝ)) j x) := by
  have hm : Measurable (fun x => (HeatStart.evolve ν δ x)^α) :=
    (Absorption.joint_heat.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const _
  exact forward_payoff_fubini _ (fwd_weight_meas hX t δ ν)
    (fwd_weight_bounds (X:=X) t δ ν) _ (field_slice_meas hu t)
    (fun _ => NNReal.coe_nonneg _) _ hm
    (smooth_power_mass_bound ν hh hd hL hcap hα).1
    (fun _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hj hq hK hmom

theorem actualForwardRead_bound (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hh : 0 < h) {δ : ℝ} (hd : h ≤ δ) (hL : 0 ≤ L) (hα : 1 ≤ α)
    (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K) (t : ℝ≥0) (ν : FiniteMeasure ℝ)
    (hcap : mass ν ≤ L)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    actualForwardRead P B X u α j δ t ν ≤
      ENNReal.ofReal ((1+K)*(heatKernel h 0*L)^(α-1)*L) := by
  rw [actualForwardRead_fubini hX hu hh hd hL hα hj hq hK t ν hcap hmom]
  apply ENNReal.ofReal_le_ofReal
  let g (x : ℝ) := (HeatStart.evolve ν δ x)^α
  let w := weightedMean P B (fun ω => Real.exp (-pair δ (X t ω) ν)) (fun z => (u t z.1 z.2:ℝ)) j
  have hg := (smooth_power_mass_bound ν hh hd hL hcap hα).1
  have hw := weightedMean_meas (P:=P) (B:=B) (j:=j) _ (fwd_weight_meas hX t δ ν)
    _ (field_slice_meas hu t)
  have hb : ∀ᵐ x ∂volume, w x ∈ Icc (0:ℝ) (1+K) := hmom.mono fun x hx =>
    weightedMean_bound _ (fwd_weight_bounds (X:=X) t δ ν) _ (field_slice_meas hu t)
      (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have hi : Integrable (fun x => g x*w x) := by
    apply (hg.const_mul (1+K)).mono' (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards [hb] with x hx
    change ‖g x*w x‖ ≤ (1+K)*g x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hx.1),mul_comm (1+K)]
    exact mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)
  calc
    _ = ∫ x, g x*w x := rfl
    _ ≤ ∫ x, (1+K)*g x := by
      apply integral_mono_ae hi (hg.const_mul _)
      filter_upwards [hb] with x hx
      rw [mul_comm (1+K)]
      exact mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)
    _ = (1+K)*(∫ x, g x) := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (smooth_power_mass_bound ν hh hd hL hcap hα).2 (by positivity)

theorem actualForwardRead_tendsto (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hh : 0 < h) (hL : 0 ≤ L) (hα : 1 ≤ α) (hj : 0 ≤ j) (hq : j < q) (hK : 0 ≤ K)
    (t : ℝ≥0) (ν : ℕ → FiniteMeasure ℝ) (ν₀ : FiniteMeasure ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 h)) (hd : ∀ n, h ≤ δ n) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hcap : ∀ n, mass (ν n) ≤ L) (hcap₀ : mass ν₀ ≤ L)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => actualForwardRead P B X u α j (δ n) t (ν n)) atTop
      (𝓝 (actualForwardRead P B X u α j h t ν₀)) := by
  let G (n : ℕ) (x : ℝ) := (HeatStart.evolve (ν n) (δ n) x)^α
  let g (x : ℝ) := (HeatStart.evolve ν₀ h x)^α
  let U (z : Ω × ℝ) := (u t z.1 z.2:ℝ)
  let W (n : ℕ) (ω : Ω) := Real.exp (-pair (δ n) (X t ω) (ν n))
  let w (ω : Ω) := Real.exp (-pair h (X t ω) ν₀)
  let Z (n : ℕ) := weightedMean P B (W n) U j
  let z := weightedMean P B w U j
  have hG (n : ℕ) : Integrable (G n) := (smooth_power_mass_bound (ν n) hh (hd n) hL (hcap n) hα).1
  have hg : Integrable g := (smooth_power_mass_bound ν₀ hh le_rfl hL hcap₀ hα).1
  have hZ (n : ℕ) : Measurable (Z n) := weightedMean_meas _ (fwd_weight_meas hX t (δ n) (ν n)) _ (field_slice_meas hu t)
  have hz : Measurable z := weightedMean_meas _ (fwd_weight_meas hX t h ν₀) _ (field_slice_meas hu t)
  have hZn (n : ℕ) : ∀ᵐ x ∂volume, Z n x ∈ Icc (0:ℝ) (1+K) := hmom.mono fun x hx =>
    weightedMean_bound _ (fwd_weight_bounds (X:=X) t (δ n) (ν n)) _ (field_slice_meas hu t)
      (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have hzn : ∀ᵐ x ∂volume, z x ∈ Icc (0:ℝ) (1+K) := hmom.mono fun x hx =>
    weightedMean_bound _ (fwd_weight_bounds (X:=X) t h ν₀) _ (field_slice_meas hu t)
      (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => Z n x) atTop (𝓝 (z x)) := by
    filter_upwards [hmom] with x hx
    exact weightedMean_tendsto (fun n => fwd_weight_meas hX t (δ n) (ν n))
      (fwd_weight_meas hX t h ν₀) (fun n => fwd_weight_bounds (X:=X) t (δ n) (ν n))
      (fwd_weight_bounds (X:=X) t h ν₀) U (field_slice_meas hu t)
      (fun _ => NNReal.coe_nonneg _) hj hq hK x hx
      (ae_of_all _ (fwd_weight_tendsto (X:=X) t hh hδ hν))
  have hL1 : Tendsto (fun n => ∫ x, |G n x-g x|) atTop (𝓝 0) :=
    power_L1_tendsto hα (mul_nonneg (heatKernel_nonneg _ _) hL)
      (fun n => HeatStart.integrable _ (hh.trans_le (hd n))) (HeatStart.integrable _ hh)
      (fun n => smooth_mass_bound (ν n) hh (hd n) (hcap n)) (smooth_mass_bound ν₀ hh le_rfl hcap₀)
      (evolve_L1_tendsto hh hδ (fun n => hh.trans_le (hd n)) hν)
  have ht := weighted_L1_mean_tendsto (K:=1+K) (by positivity) hG hg
    (fun _ _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)
    (fun _ => Real.rpow_nonneg (HeatStart.nonneg _ _ _) _) hZ hz hZn hzn hlim hL1
  have hread (n : ℕ) : actualForwardRead P B X u α j (δ n) t (ν n) =
      ENNReal.ofReal (∫ x, G n x*Z n x) :=
    actualForwardRead_fubini hX hu hh (hd n) hL hα hj hq hK t (ν n) (hcap n) hmom
  have hread' : actualForwardRead P B X u α j h t ν₀ = ENNReal.ofReal (∫ x, g x*z x) :=
    actualForwardRead_fubini hX hu hh le_rfl hL hα hj hq hK t ν₀ hcap₀ hmom
  rw [hread']
  simp_rw [hread]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.field_slice_meas
#print axioms G04.Dual.Grid.fwd_weight_meas
#print axioms G04.Dual.Grid.fwd_weight_tendsto
#print axioms G04.Dual.Grid.actualForwardRead_fubini
#print axioms G04.Dual.Grid.actualForwardRead_bound
#print axioms G04.Dual.Grid.actualForwardRead_tendsto
