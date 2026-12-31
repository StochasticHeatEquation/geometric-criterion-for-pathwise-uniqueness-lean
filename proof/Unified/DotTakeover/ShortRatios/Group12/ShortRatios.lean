import SHEUnified.ZoomAccessEvent
import SHEUnified.ZoomAccessTheorem
import SHEUnified.ZoomPropagation
import Unified.Local17.KernelScale
import Unified.Local17.WeakHeat
import Unified.Local17.ShortHits
import Unified.Local17.ZoomInterpolation
import Unified.Local19.ActualShortSquares

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical

namespace SHEUnified.Group12
universe v

/-- Every short ratio, including 1. The whole box conclusion uses access
    below b, not an additional moment assumption at each starting point. -/
theorem short_ratios {K : Law} {α γ b : ℝ} (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex α γ
    (∃ C : ℝ, 0 ≤ C ∧ shortSquares K k b C) ∧
    shortHits K k b ∧
    (∃ η C : ℝ, η ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧ ∀ μ : FM,
      Integrable (fun ν => Unified.Local17.Physical.moment ν 128) (full K k b μ) ∧
      (∫ ν, Unified.Local17.Physical.moment ν 128 ∂full K k b μ) ≤
        C * Unified.Local17.Physical.moment μ 1 ^ (1-η) * Unified.Local17.Physical.moment μ 128 ^ η) := by
  let k := powerIndex α γ
  have starts := (actual_states actual).1
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  let a := min (b/2) (1/32)
  have ha : a ∈ Ioo (0:ℝ) (1/16) :=
    ⟨lt_min (half_pos hb.1) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have ah : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have ab : a ≤ b := (min_le_left _ _).trans (half_le_self hb.1.le)
  have hits := short_hits_of_access starts sem ah (ZoomAccess.actual_each actual a ha)
  refine ⟨Unified.Local19.actual_short_squares actual hb,?_,exponent b,
    b ^ (-k) * price b,exponent_mem hb,
    mul_pos (Real.rpow_pos_of_pos hb.1 _) (price_pos hb.1),?_⟩
  · intro L hL ne
    obtain ⟨M,p,hm,hp,h⟩ := hits L hL ne
    exact ⟨M,p,hm,hp,fun s hs => h s ⟨ab.trans hs.1,hs.2⟩⟩
  · intro μ
    obtain ⟨hi,he⟩ := wide_short ((starts μ).heat b ⟨hb.1,hb.2.le⟩) hb.1 k
    refine ⟨hi,he.trans_le ?_⟩
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (moment_interpolate hb μ) (Real.rpow_nonneg hb.1.le _)

/-- K is chosen before the ratio, the initial state and the solution universe. -/
theorem common_short_ratios {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ K : Law, actualLaw.{0} K α γ ∧ (∀ J : Law, actualLaw.{v} J α γ → J = K) ∧
      ∀ b ∈ Ioo (0:ℝ) 1,
      (∃ C : ℝ, 0 ≤ C ∧ shortSquares K (powerIndex α γ) b C) ∧
      shortHits K (powerIndex α γ) b ∧
      ∃ η C : ℝ, η ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧ ∀ μ : FM,
        Integrable (fun ν => Unified.Local17.Physical.moment ν 128) (full K (powerIndex α γ) b μ) ∧
        (∫ ν, Unified.Local17.Physical.moment ν 128 ∂full K (powerIndex α γ) b μ) ≤
          C * Unified.Local17.Physical.moment μ 1 ^ (1-η) * Unified.Local17.Physical.moment μ 128 ^ η := by
  obtain ⟨K,a,_⟩ := ZoomAccess.zoom_access_power.{0} ha hg
  exact ⟨K,a,fun _ h => ZoomAccess.actual_same.{v,0} h a,fun _ hb => short_ratios a hb⟩


/-- Identification on the solution's own space. Taking c=1 uses the
    initial marginal and requires no positive-time density at zero. -/
theorem path_zoom_law {Ω : Type v} [m : MeasurableSpace Ω]
    {P : Measure Ω} {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α k c : ℝ} {K : Law} {μ : FM}
    (hX : realizedHeat K α μ P G X u) :
    P.map (fun ω => focus c k 0 (X (1-c).toNNReal ω)) = full K k c μ := by
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),← hX.2.1 _,
    Measure.map_map (focus_meas _ _ _) (show Measurable (X (1-c).toNNReal)
      from hX.1.adapted.measurable)]
  rfl

end SHEUnified.Group12
end

#check SHEUnified.Group12.short_ratios
#print axioms SHEUnified.Group12.short_ratios
#check SHEUnified.Group12.common_short_ratios
#print axioms SHEUnified.Group12.common_short_ratios

#check SHEUnified.Group12.path_zoom_law
#print axioms SHEUnified.Group12.path_zoom_law
