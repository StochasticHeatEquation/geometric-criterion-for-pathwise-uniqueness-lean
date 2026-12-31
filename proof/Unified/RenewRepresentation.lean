import Unified.RenewDual
import Unified.RenewRestart

/-! Reconstruction from random heat starts by compact spacetime tests. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Clock Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {α : ℝ} {T : ℝ≥0} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {M : ℝ≥0 → Ω → Conv.Space}

theorem RandomPaths.linear_bound (h : RandomPaths P F α ξ X u) :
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


theorem RandomPaths.linear_clock (h : RandomPaths P F α ξ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u 1 ω p ∂spaceTime T) < ∞ := by
  filter_upwards [h.cadlag, RandomPaths.linear_bound h] with ω hx hb
  intro T
  obtain ⟨L, hL⟩ := below_some_level hx T
  exact (hb T L hL).trans_lt (ENNReal.mul_lt_top (by simp) (by simp))

open Unified.Conv

theorem RandomPaths.field_integrable (h : RandomPaths P F α ξ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (Conv.field T u ω) volume := by
  filter_upwards [h.linear_clock] with ω hw
  intro T
  rw [Conv.field, integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn, ← spaceTime_eq]
  constructor
  · have hm := (Clock.measurable_power h.predictable 1 ω).ennreal_toReal
    simpa [Clock.power] using hm.aestronglyMeasurable (μ := Clock.spaceTime T)
  · rw [hasFiniteIntegral_iff_eNorm]
    simpa [Clock.power] using hw T

theorem random_represents (h : RandomPaths P F α ξ X u)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T (ξ ω) + M T ω)) :
    ∀ᵐ ω ∂P, Represents T (ξ ω) u M ω := by
  have hid : ∀ᵐ ω ∂P, Conv.field T u ω =ᵐ[volume] (init T (ξ ω) + M T ω : Space) := by
    refine separate (f := Conv.field T u) (k := fun ω => ⇑(init T (ξ ω) + M T ω : Space))
      ((h.field_integrable).mono fun _ hw => (hw T).locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [h.field_integrable, he G] with ω hi hj
    rw [integral_field (hi T), hj, test_pair]
  filter_upwards [hid] with ω hw
  refine ⟨(Lp.memLp _).ae_eq hw.symm, hw, (field_ae hw).trans ?_⟩
  have add : (init T (ξ ω) + M T ω : Space) =ᵐ[Clock.spaceTime T]
      (⇑(init T (ξ ω)) + ⇑(M T ω)) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [add, init_ae T (ξ ω)] with p hp hi
  rw [hp, Pi.add_apply, hi]
end Unified.Shift
