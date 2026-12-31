import Unified.Theory12.TimeSlice
import Unified.LipMild
import Unified.LipDriver
import Unified.HolderTrace

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

variable [F.IsRightContinuous] [F.IsComplete P]

open Couple Conv

theorem native_energy (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ N v) :
    LocallySquareIntegrable P (realField v) := by
  have hc := Lip.shifted_coeff MeasurableSet.univ hξ hg hg'
  intro s
  obtain ⟨M,_,hm⟩ := h.mild hc.meas hc.nonneg s
  filter_upwards [hm] with ω hw
  have he : MemLp (Lip.slice (realField v) ω) 2 (Clock.spaceTime s) := by
    rw [spaceTime_eq]
    refine (hw.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    simp only [field,Set.indicator_of_mem hp]
    rfl
  have hf := he.eLpNorm_lt_top
  rw [Lip.norm_energy (real_pred h.paths.predictable)] at hf
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hf
  exact lt_irrefl _ hf

end Unified.Theory12
