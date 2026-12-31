import Unified.Local17.KernelScale
import Unified.Local17.Realization
import Unified.Local17.GaussianPaths
import Unified.Local18.SiteTest
import Unified.Local18.ActualPositiveBands

/-! Fixed positive marginals and the physical-to-unit site change of variables.
The null set for regularity can depend on the time and on the starting law. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Unified.Local16
open Shift Local17.Physical Local18

universe v

variable {K : Law} {α γ b : ℝ}

/-- Includes the absorbing start, via the same marginal representation. -/
theorem actual_regular_at (actual : actualLaw.{v} K α γ) (ξ : FM)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ν ∂K t ξ, ν ∈ regularMeasures := by
  obtain ⟨Ω,m,P,F,X,u,prob,path,law,_⟩ := (actual_states actual).1 ξ
  obtain ⟨f,_,hf⟩ := path.fixed t ht
  rw [← law t]
  refine (ae_map_iff path.adapted.measurable.aemeasurable
    (p := fun ν => ν ∈ regularMeasures) measurable_regularMeasures).mpr ?_
  exact hf.mono fun ω hw => ⟨f ω,hw⟩

/-- Identify the continuous density everywhere by uniqueness, including at 0. -/
theorem scaled_site_read (hb : 0 < b) (k x : ℝ) {ν : FM} (hr : ν ∈ regularMeasures) :
    readProfile (focus b k x ν) 0 = (b ^ (-k)).toNNReal * readProfile ν x := by
  have hd := Local17.Zoom.focus_density (Real.toNNReal_pos.mpr hb) k x
    (recoveredProfile ν).continuous.measurable (recover_spec hr)
  rw [Real.coe_toNNReal _ hb.le] at hd
  let g := fun z => (b ^ (-k)).toNNReal * recoveredProfile ν (x + Real.sqrt b * z)
  have cg : Continuous g := continuous_const.mul ((recoveredProfile ν).continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  have reg : focus b k x ν ∈ regularMeasures := ⟨g,cg,hd⟩
  have eq := Paths.density_unique (recoveredProfile (focus b k x ν)).continuous cg
    ((recover_spec reg).symm.trans hd)
  simpa only [readProfile,g,mul_zero,add_zero] using congrFun eq 0

theorem scaled_site_mean (hb : 0 < b) (k x : ℝ) (ξ : FM) :
    HeatStart.evolve (focus b k x ξ) 1 0 = HeatStart.evolve ξ b x / b ^ k := by
  have h := Local17.Zoom.evolve (Real.toNNReal_pos.mpr hb) zero_lt_one k x 0 ξ
  rw [Real.coe_toNNReal _ hb.le,mul_one,mul_zero,add_zero,Real.rpow_neg hb.le,
    mul_comm,← div_eq_mul_inv] at h
  exact h

end Unified.Local16
