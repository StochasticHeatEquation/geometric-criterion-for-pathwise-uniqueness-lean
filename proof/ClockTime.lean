import ClockCharge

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

open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {p : Unified.Theory11.Path I} {v : ℝ}

/-- Path-by-path integrability, with no moment condition on a random bound. -/
theorem rate_clock_int (M : Model I) (α : Stable.Index) (w : I → ℝ)
    (hp : IsCadlag p) (t : ℝ≥0) :
    IntegrableOn (fun s => pathRate M α w (p s)) (Ioc 0 t) Unified.Theory11.clock :=
  (cadlag_clock_int (jumpPower_cont M α w) hp t).sub (cellDrift_int M w hp t)

theorem rate_real_int (M : Model I) (α : Stable.Index) (w : I → ℝ)
    (hp : IsCadlag p) (v : ℝ) :
    IntegrableOn (fun s : ℝ => pathRate M α w (p s.toNNReal)) (Ioc 0 v) := by
  have h := (clock_pull _ v.toNNReal).2 (rate_clock_int M α w hp v.toNNReal)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le v.toNNReal.coe_nonneg] at h
  exact h.mono_set (Ioc_subset_Ioc_right (Real.le_coe_toNNReal _))

omit m in
theorem rate_real_identity (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) {ω : Ω} (hp : IsCadlag (X ω)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, pathRate M α w (X ω s.toNNReal)) =
      cellCharge α M X (meshWeight M w) ω t.toNNReal -
        ∫ s in Ioc 0 t.toNNReal,
          cellForm (meshWeight M w) (heat M (X ω s)) ∂Unified.Theory11.clock := by
  have e := (clock_pull (fun s => pathRate M α w (X ω s)) t.toNNReal).1
  rw [intervalIntegral.integral_of_le t.toNNReal.coe_nonneg,Real.coe_toNNReal _ ht] at e
  rw [← e,charge_integral M α hw hp]
  exact integral_sub (cadlag_clock_int (jumpPower_cont M α w) hp t.toNNReal)
    (cellDrift_int M w hp t.toNNReal)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.rate_clock_int
#print axioms Unified.Theory12.DC30.rate_clock_int
#check Unified.Theory12.DC30.rate_real_int
#print axioms Unified.Theory12.DC30.rate_real_int
#check Unified.Theory12.DC30.rate_real_identity
#print axioms Unified.Theory12.DC30.rate_real_identity
