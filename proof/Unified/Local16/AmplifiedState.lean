import Unified.Local16.FirstAmplification

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal
noncomputable section
namespace Unified.Local16.Control

variable {L M : ℝ} {μ : FiniteMeasure ℝ}

open ProbabilityTheory
universe v

theorem zoomBox_meas (L : ℝ) : MeasurableSet (zoomBox L) :=
  (measurableSet_le measurable_const (heat_pair_meas zero_lt_one)).inter
    (measurableSet_le (heat_pair_meas (by norm_num : (0:ℝ) < 128)) measurable_const)

theorem amplified_meas (R : ℕ) (L B M : ℝ) :
    MeasurableSet (amplified (seed R) L B M) := by
  have hm := (seed_test R).1.continuous.measurable
  have hi := (Measure.measurable_lintegral hm.ennreal_ofReal).comp
    (show Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) from measurable_subtypeVal)
  have hp : Measurable (fun ν : FiniteMeasure ℝ => pair ν (seed R)) := by
    convert hi.ennreal_toReal using 1
    funext ν
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (seed_nonneg R))
      hm.aestronglyMeasurable
  exact (measurableSet_le measurable_const hp).inter
    (measurableSet_le (heat_pair_meas (by norm_num : (0:ℝ) < 64)) measurable_const)

theorem amplified_nonzero {f : ℝ → ℝ} {B : ℝ} (hL : 0 < L) (hM : 1 ≤ M)
    (h : μ ∈ amplified f L B M) : μ ≠ 0 := by
  rintro rfl
  have hh := h.1
  have hp : 0 < 1/(4*L) * M := mul_pos (by positivity) (zero_lt_one.trans_le hM)
  exact hp.not_ge (by simpa [pair,FiniteMeasure.toMeasure_zero] using hh)

theorem amplified_law {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {F : Filtration ℝ≥0 m} (h : Adapted F X)
    (t : ℝ≥0) (R : ℕ) (L B M : ℝ) :
    (P.map (X t)).real (amplified (seed R) L B M) =
      P.real {w | X t w ∈ amplified (seed R) L B M} := by
  rw [measureReal_def,Measure.map_apply ((h t).mono (F.le t) le_rfl) (amplified_meas R L B M)]
  rfl

end Unified.Local16.Control
