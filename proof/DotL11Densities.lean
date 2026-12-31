import DotL11Cells
import Unified.ResolveWalshMart
import Unified.ResolvePoissonLimit

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
open Unified Unified.Gaussian Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {H : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
  (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
set_option maxHeartbeats 1600000

def whiteDensity (n : ℕ) (t : ℝ≥0) (ω : Ω) := Real.exp (cutLog W h hl n t ω)

theorem white_adapted (n : ℕ) (t : ℝ≥0) :
    Measurable[F t] (whiteDensity W h hl n t) := by
  have hs := ((localIntegral_spec W h hl).2.2.2.2 n).stronglyAdapted t
  have he := ((h.stopField (h.isStoppingTime_energyStop n)).measurable_pathEnergy t)
  have he' : Measurable[F t] (stoppedProcess (pathEnergy H) (energyStop H n) t) := by
    rwa [show stoppedProcess (pathEnergy H) (energyStop H n) t =
      pathEnergy (stopField (energyStop H n) H) t from (funext (stop_clock _ _ t)).symm]
  exact ((measurable_const.mul hs.measurable).sub he'.ennreal_toReal).exp

theorem white_integrable (n : ℕ) (t : ℝ≥0) : Integrable (whiteDensity W h hl n t) P := by
  refine ⟨((white_adapted W h hl n t).mono (F.le _) le_rfl).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have h1 := cutLog_total W h hl n t MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ] at h1
  refine lt_of_eq_of_lt (Eq.trans (lintegral_congr ?_) h1) ENNReal.one_lt_top
  intro ω
  rw [← ofReal_norm,whiteDensity,Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

theorem white_martingale (n : ℕ) : Martingale (whiteDensity W h hl n) F P := by
  refine ⟨fun t => (white_adapted W h hl n t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (white_integrable W h hl n t)
    (fun _ _ _ => (white_integrable W h hl n s).integrableOn) ?_
    (white_adapted W h hl n s).aestronglyMeasurable).symm
  intro A hA _
  have hi (r) : (∫ ω in A, whiteDensity W h hl n r ω ∂P) =
      (∫⁻ ω in A, posExp (cutLog W h hl n r ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      ((white_integrable W h hl n r).integrableOn.aestronglyMeasurable)
  rw [hi,hi]
  exact congrArg ENNReal.toReal (cutLog_set W h hl n hst hA).symm

open Unified.Stable in
theorem marked_martingale {a : Index} {D : MarkedPRM a P F}
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D g I)
    (hn : ∀ z, 0 ≤ g z)
    (hb : ∀ t, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᵐ ω ∂P, spent a g ω t ≤ K) :
    Martingale (Laplace.density a g I) F P :=
  hi.laplace_martingale hn hb

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
end
