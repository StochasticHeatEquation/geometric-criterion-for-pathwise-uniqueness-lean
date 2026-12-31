import Unified.Local17.PhysicalKernel
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The measurable functions obtained using FiniteMeasure's Giry instance
are Borel for weak convergence, as required in the manuscript. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem weak_evaluation :
    @Measurable FM (Measure ℝ) (borel FM) inferInstance (fun μ => μ.toMeasure) := by
  let _ : MeasurableSpace FM := borel FM
  let _ : BorelSpace FM := ⟨rfl⟩
  have ev (A : Set ℝ) (hA : IsClosed A) : Measurable (fun μ : FM => μ.toMeasure A) := by
    apply UpperSemicontinuous.measurable
    apply upperSemicontinuous_iff_limsup_le.mpr
    intro μ
    exact FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (show Tendsto (fun ν : FM => ν) (𝓝 μ) (𝓝 μ) from tendsto_id) hA
  exact Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    ev (ev univ isClosed_univ)

theorem giry_le_weak : (inferInstance : MeasurableSpace FM) ≤ borel FM := by
  exact weak_evaluation.comap_le

theorem weak_measurable {G : FM → ℝ} (m : Measurable G) :
    @Measurable FM ℝ (borel FM) inferInstance G :=
  m.mono giry_le_weak le_rfl

theorem weak_measurable_state {f : State → ℝ} (m : Measurable f) :
    @Measurable State ℝ (borel State) inferInstance f := by
  have h : @Measurable State FM (borel State) (borel FM) Subtype.val := by
    let _ : MeasurableSpace FM := borel FM
    let _ : BorelSpace FM := ⟨rfl⟩
    let _ : MeasurableSpace State := borel State
    let _ : BorelSpace State := ⟨rfl⟩
    exact continuous_subtypeVal.measurable
  have e : restoreZero 0 f ∘ Subtype.val = f := funext (restoreZero_val f)
  rw [← e]
  exact (weak_measurable (restore_meas m)).comp h

end Unified.Local17.Physical
