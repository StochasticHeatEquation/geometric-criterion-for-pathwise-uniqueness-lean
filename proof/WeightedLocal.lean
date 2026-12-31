import WeightedSpace
import WeightedArea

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
open Unified.Local16 (driver)
open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {R : ℝ≥0 → Ω → ℝ}

def cellCharge (α : Stable.Index) (M : Model I) (X : Ω → Unified.Theory11.Path I)
    (w : I → ℝ) (ω : Ω) (t : ℝ≥0) :=
  (∫⁻ s in Ioc (0:ℝ≥0) t, ∑ i,
    ENNReal.ofReal M.l * ‖w i * (amp M i (X ω) s / M.l)‖ₑ ^ α.val
      ∂Unified.Theory11.clock).toReal

theorem charge_eq (h : Compensated N (driver (cellField M X w)) R)
    (hw : ∀ i, 0 ≤ w i) (ω : Ω) (t : ℝ≥0) :
    Laplace.area α (driver (cellField M X w)) t ω = cellCharge α M X w ω t := by
  rw [cell_area_all h hw]
  unfold amplitudeClock cellCharge
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ≥0)) (b:=t))] with s hs
  exact space_power M X w α ω hs.1

/-- For the actual compensated forward system, only the deterministic
rate calculus along paths remains. No martingale or law of the lattice
exponent and no expectation identity is postulated. -/
def weighted_local (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    {p : ℝ → Ω → ℝ} {v : ℝ} (hp : RatePast F p)
    (hi : ∀ᵐ ω ∂P, IntegrableOn (fun t => p t ω) (Ioc 0 v))
    (ht : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 v,
      (∫ s in Ioc 0 t, p s ω) =
        cellCharge α M X w ω t.toNNReal -
          ∫ s in Ioc 0 t.toNNReal, cellForm w (heat M (X ω s)) ∂Unified.Theory11.clock) :
    LocalExp P F p (fun s ω => Real.exp (-cellForm w (X ω s.toNNReal))) v := by
  classical
  have hg : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 v, 0 ≤ cellForm w (X ω t.toNNReal) := by
    filter_upwards [forever_order (isStoppingTime_const F 0) hx hx] with ω ho t _
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((ho le_rfl _ bot_le).2 ha i)
  let h := weighted_forever hx hw
  let R := h.choose
  have hr := h.choose_spec
  refine hp.local_of_prm hi hg hr.1 hr.2.1 (cellForm w a) ?_
  filter_upwards [ht,hr.2.2] with ω he hw' t htv
  rw [he t htv,hw' t.toNNReal,charge_eq hr.1 hw]
  ring

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.charge_eq
#print axioms Unified.Theory12.DC30.charge_eq
#check Unified.Theory12.DC30.weighted_local
#print axioms Unified.Theory12.DC30.weighted_local
