import Unified.DotTakeover.G04Laplace.G04HeatApproxR4
import Unified.DotTakeover.G04Laplace.G04HeatContractR2
import Mathlib.MeasureTheory.Function.ContinuousMapDense
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Smooth

/-- Exact L1 contraction of the original Gaussian heat evolution on
two finite nonnegative densities. -/
theorem evolve_L1_diff_le {μ ν : FiniteMeasure ℝ} {f g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hν : ν.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hf : Integrable f) (hg : Integrable g) (hfm : Measurable f) (hgm : Measurable g)
    (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y) {h : ℝ} (hh : 0 < h) :
    (∫ y, |HeatStart.evolve μ h y-HeatStart.evolve ν h y|) ≤ ∫ y, |f y-g y| := by
  let ρ := densityState (fun y => |f y-g y|) ((hf.sub hg).abs) (fun y => abs_nonneg _)
  have hle (x : ℝ) : |HeatStart.evolve μ h x-HeatStart.evolve ν h x| ≤ HeatStart.evolve ρ h x := by
    let k := fun y => heatKernel h (x-y)
    have hk : Measurable k := ((continuous_heatKernel hh).comp (continuous_const.sub continuous_id)).measurable
    have hkv : ∀ᵐ y ∂volume, ‖k y‖ ≤ heatKernel h 0 := ae_of_all _ fun y => by
      unfold k
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hh _
    have hki {w : ℝ → ℝ} (hw : Integrable w) : Integrable (fun y => k y*w y) :=
      (hw.mul_bdd hk.aestronglyMeasurable hkv).congr (ae_of_all _ fun _ => mul_comm _ _)
    rw [evolve_density_eq hμ hfn hfm,evolve_density_eq hν hgn hgm,
      evolve_density_eq (μ:=ρ) (g:=fun y => |f y-g y|) rfl (fun y => abs_nonneg _) (continuous_abs.measurable.comp (hfm.sub hgm))]
    change |(∫ y, k y*f y)-(∫ y,k y*g y)| ≤ ∫ y,k y*|f y-g y|
    rw [← integral_sub (hki hf) (hki hg)]
    have hnorm : |∫ y, k y*f y-k y*g y| ≤ ∫ y, ‖k y*f y-k y*g y‖ := norm_integral_le_integral_norm _
    refine hnorm.trans_eq ?_
    apply integral_congr_ae
    filter_upwards with y
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),Real.norm_eq_abs]
  have hi : Integrable (fun y => |HeatStart.evolve μ h y-HeatStart.evolve ν h y|) :=
    ((HeatStart.integrable μ hh).sub (HeatStart.integrable ν hh)).abs
  refine (integral_mono hi (HeatStart.integrable ρ hh) hle).trans_eq ?_
  rw [HeatStart.mass ρ hh]
  exact densityState_mass _ ((hf.sub hg).abs) _

/-- Gaussian positive-lag heat smoothing converges to any genuine
measurable integrable nonnegative density in whole-line L1, not only
those with continuous representatives. This uses continuous compactly
supported approximation and exact L1 contraction. -/
theorem evolve_density_L1_zeroLag {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hgn : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hig : Integrable g) :
    Tendsto (fun n => ∫ y, |HeatStart.evolve μ (zeroLag n) y-g y|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f,_,hfg,hfc,hfi⟩ := hig.exists_hasCompactSupport_integral_sub_le
    (ε:=ε/4) (by positivity)
  let w : ℝ → ℝ := fun y => |f y|
  let ν := densityState w hfi.abs (fun y => abs_nonneg _)
  have hwc : Continuous w := hfc.abs
  have hwg : (∫ y, |g y-w y|) ≤ ε/4 := by
    refine (integral_mono ((hig.sub hfi.abs).abs) ((hig.sub hfi).norm) (fun y => ?_)).trans hfg
    change abs (g y - abs (f y)) ≤ ‖g y-f y‖
    calc
      abs (g y - abs (f y)) = abs (abs (g y) - abs (f y)) := by rw [abs_of_nonneg (hgn y)]
      _ ≤ abs (g y-f y) := abs_abs_sub_abs_le_abs_sub _ _
      _ = _ := rfl
  have hmass : (∫ y, HeatStart.evolve ν (zeroLag 0) y) = ∫ y, w y := by
    rw [HeatStart.mass ν (zeroLag_pos 0),densityState_mass w hfi.abs]
  have hlim : Tendsto (fun n => ∫ y, |HeatStart.evolve ν (zeroLag n) y-w y|) atTop (𝓝 0) := by
    apply scheffe (fun n => HeatStart.integrable ν (zeroLag_pos n)) hfi.abs
      (fun n => HeatStart.nonneg _ _) (fun _ => abs_nonneg _)
      (ae_of_all _ fun x => evolve_density_zeroLag (μ:=ν) (g:=w) rfl (fun _ => abs_nonneg _)
        hwc.measurable hfi.abs hwc.continuousAt)
    have he (n : ℕ) : (∫ y,HeatStart.evolve ν (zeroLag n) y) = ∫ y,w y := by
      rw [HeatStart.mass ν (zeroLag_pos n),densityState_mass w hfi.abs]
    simpa only [he] using (tendsto_const_nhds (x:=∫ y,w y))
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with n hn
  let A := fun y => HeatStart.evolve μ (zeroLag n) y
  let C := fun y => HeatStart.evolve ν (zeroLag n) y
  have hA : Integrable A := HeatStart.integrable μ (zeroLag_pos n)
  have hC : Integrable C := HeatStart.integrable ν (zeroLag_pos n)
  have hcon : (∫ y, |A y-C y|) ≤ ε/4 :=
    (evolve_L1_diff_le hμ (ν:=ν) (g:=w) rfl hig hfi.abs hmg hwc.measurable hgn
      (fun y => abs_nonneg _) (zeroLag_pos n)).trans hwg
  have hmid : (∫ y, |C y-w y|) < ε/2 := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn
    exact hn
  have hrev : (∫ y, |w y-g y|) ≤ ε/4 := by simpa only [abs_sub_comm] using hwg
  have htriangle : (∫ y, |A y-g y|) ≤
      (∫ y, |A y-C y|)+(∫ y, |C y-w y|)+(∫ y, |w y-g y|) := by
    refine (integral_mono ((hA.sub hig).abs)
      (((hA.sub hC).abs.add (hC.sub hfi.abs).abs).add (hfi.abs.sub hig).abs)
      (fun y => ?_)).trans_eq ?_
    · change |A y-g y| ≤ |A y-C y|+|C y-w y|+|w y-g y|
      calc
        |A y-g y| ≤ |A y-C y|+|C y-g y| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [abs_sub_le (C y) (w y) (g y)]
    · change (∫ y, |A y-C y|+|C y-w y|+|w y-g y|) = _
      have hi1 : Integrable (fun y => |A y-C y|) := (hA.sub hC).abs
      have hi2 : Integrable (fun y => |C y-w y|) := (hC.sub hfi.abs).abs
      have hi3 : Integrable (fun y => |w y-g y|) := (hfi.abs.sub hig).abs
      have hi12 : Integrable (fun y => |A y-C y|+|C y-w y|) := hi1.add hi2
      rw [integral_add hi12 hi3,integral_add hi1 hi2]
  change dist (∫ y, |A y-g y|) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.evolve_L1_diff_le
#print axioms G04.Dual.Smooth.evolve_density_L1_zeroLag
