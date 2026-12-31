import Unified.DotTakeover.G04Laplace.G04SmoothL1R3
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 800000
namespace G04.Dual.Smooth

def densityState (g : ℝ → ℝ) (hg : Integrable g) (hgn : ∀ y, 0 ≤ g y) : FiniteMeasure ℝ :=
  ⟨volume.withDensity (fun y => ENNReal.ofReal (g y)),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hgn)]
    exact ENNReal.ofReal_lt_top⟩⟩

theorem densityState_mass (g : ℝ → ℝ) (hg : Integrable g) (hgn : ∀ y, 0 ≤ g y) :
    (densityState g hg hgn).toMeasure.real univ = ∫ x, g x := by
  change ((volume.withDensity (fun y => ENNReal.ofReal (g y))) univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hgn),ENNReal.toReal_ofReal (integral_nonneg hgn)]

theorem evolve_density_eq {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hgn : ∀ y, 0 ≤ g y) (hmg : Measurable g) {h : ℝ} (x : ℝ) :
    HeatStart.evolve μ h x = ∫ y, heatKernel h (x-y)*g y := by
  unfold HeatStart.evolve
  rw [hμ,integral_withDensity_eq_integral_toReal_smul hmg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hgn y),smul_eq_mul,mul_comm]

def heatProb (h x : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (heatKernel h (x-y)))

theorem heatProb_isProbability {h : ℝ} (hh : 0 < h) (x : ℝ) :
    IsProbabilityMeasure (heatProb h x) := by
  constructor
  unfold heatProb
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sub hh x)
      (ae_of_all _ fun y => heatKernel_nonneg _ _),integral_heatKernel_sub hh x,ENNReal.ofReal_one]

theorem heatProb_integrable {h : ℝ} (hh : 0 < h) (x : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable g (heatProb h x) := by
  let k := fun y => heatKernel h (x-y)
  have hk : Measurable k := ((continuous_heatKernel hh).comp (continuous_const.sub continuous_id)).measurable
  have hkv : ∀ᵐ y ∂volume, ‖k y‖ ≤ heatKernel h 0 := ae_of_all _ fun y => by
    unfold k
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero hh _
  unfold heatProb
  apply (integrable_withDensity_iff_integrable_smul' hk.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  have h := hg.mul_bdd hk.aestronglyMeasurable hkv
  apply h.congr
  filter_upwards with y
  change g y*k y = (ENNReal.ofReal (k y)).toReal • g y
  rw [ENNReal.toReal_ofReal (heatKernel_nonneg _ _),smul_eq_mul,mul_comm]

theorem heatProb_integral {h : ℝ} (hh : 0 < h) (x : ℝ) (g : ℝ → ℝ) :
    (∫ y, g y ∂heatProb h x) = ∫ y, heatKernel h (x-y)*g y := by
  unfold heatProb
  have hm : Measurable (fun y => ENNReal.ofReal (heatKernel h (x-y))) :=
    ((continuous_heatKernel hh).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (heatKernel_nonneg _ _),smul_eq_mul]

/-- Jensen for the original positive-lag Gaussian heat probability, then
integration over physical space. Thus no Lα bound on the supremum of
the stopped dual profiles is needed to dominate h↓0. -/
theorem heat_power_contraction {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hgn : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hig : Integrable g)
    {α h : ℝ} (ha : 1 ≤ α) (hh : 0 < h) (hpow : Integrable (fun y => g y ^ α)) :
    Integrable (fun x => HeatStart.evolve μ h x ^ α) ∧
      (∫ x, HeatStart.evolve μ h x ^ α) ≤ ∫ x, g x ^ α := by
  let μ' := densityState (fun y => g y ^ α) hpow (fun y => Real.rpow_nonneg (hgn y) _)
  have hmp : Measurable (fun y => g y ^ α) :=
    (Real.continuous_rpow_const (zero_le_one.trans ha)).measurable.comp hmg
  have hle (x : ℝ) : HeatStart.evolve μ h x ^ α ≤ HeatStart.evolve μ' h x := by
    let : IsProbabilityMeasure (heatProb h x) := heatProb_isProbability hh x
    have hj := (convexOn_rpow ha).map_integral_le (μ:=heatProb h x)
      (f:=g) (Real.continuous_rpow_const (zero_le_one.trans ha)).continuousOn isClosed_Ici
      (ae_of_all _ hgn) (heatProb_integrable hh x hig) (heatProb_integrable hh x hpow)
    rw [heatProb_integral hh x g,show (fun y => (g y)^α) = (fun y : ℝ => y^α) ∘ g by rfl] at hj
    rw [evolve_density_eq hμ hgn hmg,
      evolve_density_eq (μ:=μ') (g:=fun y => g y^α) rfl (fun y => Real.rpow_nonneg (hgn y) _) hmp]
    exact hj.trans_eq (heatProb_integral hh x (fun y => g y^α))
  have hi : Integrable (fun x => HeatStart.evolve μ h x ^ α) := by
    apply (HeatStart.integrable μ' hh).mono'
      (((Mild.evolve_bounded μ hh).1.rpow_const (fun x => Or.inr (zero_le_one.trans ha))).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (HeatStart.nonneg _ _ _) _)]
    exact hle x
  refine ⟨hi,(integral_mono hi (HeatStart.integrable μ' hh) hle).trans_eq ?_⟩
  rw [HeatStart.mass μ' hh]
  exact densityState_mass _ hpow _

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.densityState_mass
#print axioms G04.Dual.Smooth.heatProb_isProbability
#print axioms G04.Dual.Smooth.heat_power_contraction
