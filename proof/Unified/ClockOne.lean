import Unified.Paths
import Unified.Clock
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock
open Unified.Paths

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω}

/-- Predictability implies spacetime measurability for every sample,
independently of any equation or moment assumptions. -/
theorem measurable_power (hu : Paths.PredictableField F.predictable u) (j : ℝ) (ω : Ω) :
    Measurable (power u j ω) := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono h le_rfl) le_rfl
  have hs : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) :=
    hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const (a := ω))).prodMk measurable_snd)
  exact hs.coe_nnreal_ennreal.pow_const j

theorem Below.left_mass {Y : ℝ≥0 → FiniteMeasure ℝ} {T : ℝ≥0} {L : ℕ}
    (hb : Below Y T L) (hy : IsCadlag Y) {s : ℝ≥0} (hs : 0 < s) (ht : s ≤ T) :
    ((Y.leftLim s : FiniteMeasure ℝ) : Measure ℝ) univ ≤ L := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have h : ((Y.leftLim s).mass : ℝ) ≤ L := by
    apply le_of_tendsto (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
      (hy.tendsto_nhdsLT_leftLim s))
    filter_upwards [Ioc_mem_nhdsLT hs] with t h
    exact (hb t ⟨h.1.le, h.2.trans ht⟩).le
  rw [← FiniteMeasure.ennreal_mass, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_natCast]
  exact h

/-- The linear clock admits a pathwise bound on each finite horizon. -/
theorem clock_one_bound {α : ℝ} {μ : FiniteMeasure ℝ} (h : PathData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ L : ℕ, Below (fun t => X t ω) T L →
      (∫⁻ p, power u 1 ω p ∂spaceTime T) ≤ (L : ℝ≥0∞) * T := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hx hu
  intro T L hb
  unfold spaceTime
  rw [lintegral_prod _ (measurable_power h.predictable 1 ω).aemeasurable]
  have he : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      (∫⁻ y, power u 1 ω (s, y)) ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (show Ioc (0:ℝ) (T:ℝ) ⊆ Ioi 0 from Ioc_subset_Ioi_self) hu]
      with s hs hs'
    have hmass := hb.left_mass hx (Real.toNNReal_pos.mpr hs.1)
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    change ((Function.leftLim (fun t => X t ω) s.toNNReal : FiniteMeasure ℝ) : Measure ℝ) =
      densityMeasure (u s.toNNReal ω) at hs'
    rw [hs', densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
    simpa only [power, ENNReal.rpow_one] using hmass
  apply (lintegral_mono_ae he).trans_eq
  simp [Real.volume_Ioc]

/-- Global clock when j = α γ = 1. One exceptional set works for all horizons.
No absolute continuity hypothesis on the deterministic start is required. -/
theorem clock_one {α : ℝ} {μ : FiniteMeasure ℝ} (h : PathData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u 1 ω p ∂spaceTime T) < ∞ := by
  filter_upwards [h.cadlag, clock_one_bound h] with ω hx hb
  intro T
  obtain ⟨L, hL⟩ := below_some_level hx T
  exact (hb T L hL).trans_lt (ENNReal.mul_lt_top (by simp) (by simp))

end Unified.Clock
#print axioms Unified.Clock.clock_one
