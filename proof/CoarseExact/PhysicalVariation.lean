import CoarseExact.PhysicalRate

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1400000
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- The forward-time drift density is pathwise integrable over the exact
original horizon, not only each stopped interval. -/
theorem physical_drift_integrable (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hd : 0 < δ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t => physicalCoarseDrift r γ K e R δ T X a t ω)
      (Ioc (0:ℝ) (T:ℝ)) := by
  let b := (T:ℝ)+δ
  have hm := ((volume : Measure ℝ).measurePreserving_sub_left b).restrict_preimage
    (measurableSet_Ioc (a:=δ) (b:=b))
  have hpre : (fun t : ℝ => b-t) ⁻¹' Ioc δ b = Ico (0:ℝ) (T:ℝ) := by
    ext t
    simp only [mem_preimage,mem_Ioc,mem_Ico,b]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [hpre,Measure.restrict_congr_set Ico_ae_eq_Ioc] at hm
  filter_upwards [ordinary_drift_integrable ok sol hk he hd] with ω hw
  have hi := hm.integrable_comp_of_integrable hw
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact physical_coarse_rate_eq hR hd ok.pos (show t ∈ Icc 0 (T:ℝ) from ⟨ht.1.le,ht.2⟩) ω

/-- The integrated drift has an absolutely continuous modification on the
entire physical time interval. In particular it has finite variation. -/
theorem physical_drift_ac (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hd : 0 < δ) :
    ∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval
      (fun t => ∫ u in (0:ℝ)..t, physicalCoarseDrift r γ K e R δ T X a u ω) 0 (T:ℝ) := by
  filter_upwards [physical_drift_integrable ok sol hk he hR hd] with ω hw
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hw
  exact hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.physical_drift_integrable
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.physical_drift_ac
