import DotBias6.ReadInput
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : Set Ω}
  [F.IsComplete P] [F.IsRightContinuous]


theorem read_ratio (T : ℝ≥0) (X Y : Paths.Process Ω) (d : ℝ) :
    ratio (readPath T X) (readPath T Y) d = pinAt (ratio X Y d) T := rfl

theorem read_clock
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, amplitudeClock a
      (relative A ξ γ (readPath T X) (readPath T Y) (readField T u) (readField T v)) 0 t ω =
      amplitudeClock a (relative A ξ γ X Y u v) 0 t ω := by
  let M := fun r w => massDifference X Y w r
  filter_upwards [ratio_paths_l28 hx hy 1] with ω hc t ht
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hl : upperLeft (fun s w => massDifference (readPath T X) (readPath T Y) w s) (r,ω) =
      upperLeft (fun s w => massDifference X Y w s) (r,ω) := by
    change upperLeft (pinAt M T) (r,ω) = upperLeft M (r,ω)
    rw [upperLeft_eq (Z := pinAt M T) (ω := ω) (pinAt_cadlag hk T) hr.1,
      pinAt_left M ω (hr.2.trans ht) hr.1 hk,upperLeft_eq (Z := M) (ω := ω) hk hr.1]
  simp only [relative,hl,regularGap,readField,ite_eq_left (hr.2.trans ht)]

#print axioms read_clock
end DotBias6
