import Unified.Local18.DriftMartingale

/-! The window test follows from the original dynamics for each
positive frequency, on every event in the restart past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem window_laplace (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {E : Set Ω}
    (me : MeasurableSet[F (stepIndex n 0)] E) :
    LaplaceTest (P.restrict E) (backwardWindow X a b R n)
      (windowDrift X u a b R p.a p.j n l) (halfCut n) l p.a := by
  refine ⟨cutFiltration F n,windowNoise X u p.a p.j a b R n hl,noise_initial ..,
    Locally.of_prop (noise_martingale h a b R n hl me),
    ae_restrict_of_ae (noise_path h a b R n hl),?_⟩
  intro t ht
  have ht' := (NNReal.coe_le_coe.mpr ht).trans_eq (half_real n)
  have hp := Real.rpow_pos_of_pos hl p.a
  filter_upwards [ae_restrict_of_ae (drift_identity h a b R n hl ht')] with ω hw
  let d : ℝ≥0 := ⟨testDrift X u p.a p.j a b R n hl t ω / l^p.a,
    div_nonneg (test_drift_nonneg ..) hp.le⟩
  have ed : (d:ℝ) = testDrift X u p.a p.j a b R n hl t ω / l^p.a := rfl
  refine ⟨d,?_,?_⟩
  · rw [← ENNReal.ofReal_coe_nnreal]
    rw [ed]
    rw [ENNReal.ofReal_div_of_pos hp,hw,ENNReal.div_eq_inv_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul]
  change windowExp X a b R n l t ω = windowExp X a b R n l 0 ω +
    l^p.a * (windowNoise X u p.a p.j a b R n hl t ω + (d:ℝ))
  simp only [windowNoise,min_eq_right ht,ed]
  field_simp
  ring

end Unified.Local18
