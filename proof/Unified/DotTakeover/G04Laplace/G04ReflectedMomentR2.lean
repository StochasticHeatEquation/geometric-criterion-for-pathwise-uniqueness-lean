import Unified.DotTakeover.G04Laplace.G04GridStepMeasR2
import Unified.DotTakeover.G04Laplace.G04MomentWindowR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid
open Weights

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {u : Paths.Field Ω} {R T : ℝ≥0} {q K : ℝ}

/-- Reflected physical time slicing of the actual predictable moment
window, retaining only the original a.e. x/time bound. -/
theorem reflected_density_moment (hu : Paths.PredictableField F.predictable u) (hTR : T ≤ R)
    (hq : 0 ≤ q)
    (hm : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ x ∂volume,
      (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K := by
  have hmapp : MapsTo (fun s : ℝ => (R:ℝ)-s) (Ioc (0:ℝ) (T:ℝ))
      (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ)) := by
    intro s hs
    rw [NNReal.coe_sub hTR]
    exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hqp := (((volume : Measure ℝ).measurePreserving_sub_left (R:ℝ)).quasiMeasurePreserving.restrict hmapp).prodMap
    (QuasiMeasurePreserving.id (volume : Measure ℝ))
  have h := hqp.ae hm
  have hp : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod volume,
      (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^q) ∂P) ≤ ENNReal.ofReal K := by
    filter_upwards [h] with p hp
    simpa only [Prod.map_fst,Prod.map_snd,id_eq,← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hq,ENNReal.ofReal_coe_nnreal] using hp
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hu' : Measurable (fun z : (ℝ × ℝ) × Ω => (u ((R:ℝ)-z.1.1).toNNReal z.2 z.1.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp
      (((measurable_const.sub measurable_fst.fst).real_toNNReal.prodMk measurable_snd).prodMk measurable_fst.snd))
  have hmeas : Measurable (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^q) ∂P) :=
    (hu'.pow_const _).ennreal_ofReal.lintegral_prod_right'
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas measurable_const)).mp hp

end G04.Dual.Grid
#print axioms G04.Dual.Grid.reflected_density_moment
