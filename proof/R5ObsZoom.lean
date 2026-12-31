import R5Mask
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {A : Set Ω} {f : ℝ → ℝ}

open TopologicalSpace
variable {h : ℝ≥0} {ξ : ℝ}

omit m in
theorem tested_obs (hξ : 0 < ξ) (hγ : 0 ≤ γ) (X : Paths.Process Ω) (f : ℝ → ℝ) :
    tested ξ γ X f = obs (whole hξ) γ (leftDensity X) f := by
  funext t ω y
  have hz := NNReal.coe_nonneg (leftDensity X t ω y)
  have hk := sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left hz) hγ)
  simp [tested,Couple.testField,Couple.shifted,obs,integrand,amplitude,Strong.Fixed.scheme,
    whole,Real.coe_toNNReal _ hk]

theorem obs_zoom (hξ : 0 < ξ) (hγ : 1/2 ≤ γ ∧ γ < 1) (hh : 0 < h) (x : ℝ)
    (pX : Paths.PredictableField F.predictable (leftDensity X))
    (hf : IsTest f)
    (p : PredictableField F (tested ξ γ X (Zoom.pullTest h x f)))
    (i : LocallySquareIntegrable P (tested ξ γ X (Zoom.pullTest h x f))) :
    let k := Physical.powerIndex 2 γ
    let G := obs (zoomFixed (whole hξ) hh k x) γ (Zoom.field h k x (leftDensity X)) f
    ∃ (v : PredictableField (Zoom.changed F hh) G) (j : LocallySquareIntegrable P G),
    ∀ᵐ ω ∂P, ∀ t, localIntegral (Zoom.noise W hh x) v j t ω =
        (h:ℝ)^(-k-1/2) * localIntegral W p i (h*t) ω := by
  intro k G
  have e : ∀ t ω y, G t ω y = ((h:ℝ)^(-k))^γ *
      tested ξ γ X (Zoom.pullTest h x f) (h*t) ω (x+Real.sqrt h*y) := by
    rw [tested_obs hξ (by linarith [hγ.1])]
    exact zoom_white_integrand (whole hξ) hh k γ x f (leftDensity X)
  have v : PredictableField (Zoom.changed F hh) G :=
    predictable_integrand (amplitude_pred _ _ (Zoom.field_predictable hh k x pX)) 1
      (hf.1.continuous.measurable.comp measurable_snd)
  have j : LocallySquareIntegrable P G := Zoom.local_energy hh e i
  refine ⟨v,j,?_⟩
  have walsh (t : ℝ≥0) := Zoom.local_zoom W hh e p i v j t
  simp_rw [Zoom.coefficient hh hγ.2 k rfl] at walsh
  filter_upwards [ae_all_iff.mpr fun n => walsh (denseSeq ℝ≥0 n)] with w he
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (Zoom.noise W hh x) v j).1.1 w)
    (continuous_const.mul (((localIntegral_spec W p i).1.1 w).comp
      (continuous_const.mul continuous_id))) (funext he))

end DotCM.Fields
#check @DotCM.Fields.tested_obs
#print axioms DotCM.Fields.tested_obs
#check @DotCM.Fields.obs_zoom
#print axioms DotCM.Fields.obs_zoom
