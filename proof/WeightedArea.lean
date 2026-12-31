import WeightedCells
import DotBias6.Weak06

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Stable.Laplace
open Unified.Local16 (driver signed_driver_section scaled_mark_clock)
variable {a : State I} {w : I → ℝ}
    {R : ℝ≥0 → Ω → ℝ} {B : Ω → ℝ≥0 → ℝ → ℝ}

/-- No exceptional set depending on time or path. The nonnegative
real integral is evaluated through its extended integral (also when
its value is infinite, as both real conversions are then zero). -/
theorem driver_area_all (h : Compensated N (driver B) R) (hb : ∀ ω s y, 0 ≤ B ω s y)
    (ω : Ω) (T : ℝ≥0) :
    Laplace.area α (driver B) T ω = (amplitudeClock α B 0 T ω).toReal := by
  have hm : Measurable psi := by unfold psi; fun_prop
  obtain ⟨hi,he⟩ := laplace_compensator α (show 0 ≤ (1:ℝ) by norm_num)
  simp only [one_mul,Real.one_rpow] at hi he
  have hc := scaled_mark_clock α (f := psi) hm (by simp) hi (fun _ _ => psi_nonneg _)
    ω T (hb ω) (signed_driver_section h.predictable ω)
  change (∫ z, psi z ∂marks α) = 1 at he
  rw [he,ENNReal.ofReal_one,one_mul] at hc
  have hz : ∀ᵐ p ∂intensity α, 0 < p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Local16.marks_pos α))
  unfold Laplace.area
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => psi (driver B (ω,p))) (ae_of_all _ (fun _ => psi_nonneg _))
    (hm.comp (h.predictable.measurable.comp
      (measurable_prodMk_left (x := ω)))).aestronglyMeasurable, ← hc]
  apply congrArg ENNReal.toReal
  refine lintegral_congr_ae ((ae_restrict_of_ae hz).mono fun p hp => ?_)
  simp [driver,max_eq_left hp.le]

theorem cell_area_all (h : Compensated N (driver (cellField M X w)) R)
    (hw : ∀ i, 0 ≤ w i) (ω : Ω) (t : ℝ≥0) :
    Laplace.area α (driver (cellField M X w)) t ω =
      (amplitudeClock α (cellField M X w) 0 t ω).toReal :=
  driver_area_all h (field_pos M X hw) ω t

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.driver_area_all
#print axioms Unified.Theory12.DC30.driver_area_all
#check Unified.Theory12.DC30.cell_area_all
#print axioms Unified.Theory12.DC30.cell_area_all
