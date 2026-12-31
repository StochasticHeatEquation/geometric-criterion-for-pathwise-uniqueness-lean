import Unified.Local16.StrongOrder
import Unified.Local16.StrongSeriesActual

/- Apply the actual regularized family construction with a shared old noise.
The comparison is concluded in the original filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open SHEClosed.Actual.Tight.Series
variable {ν : State}

theorem white_order {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (y : WhitePath W b.scheme γ ν Y v)
    (hle : μ.toMeasure ≤ ν.toMeasure) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) := by
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨Q,hQ,V,Z,w,hq,hf,he,hz,ho⟩ := white_series_above M W b.scheme x.range.1 x.range.2
  exact white_extension (W:=W) (V:=V) (b:=b) hq (fun t => Measurable.of_comap_le (hf t))
    (fun A => EventuallyEq.of_eq (he A).symm)
    x y (hz false) (hz true) (ho.mono fun _ hw => hw false true hle)

theorem marked_order {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (y : MarkedPath D b.scheme γ ν Y v)
    (hle : μ.toMeasure ≤ ν.toMeasure) :
    ∀ᵐ w ∂P, Dom (fun t => X t w) (fun t => Y t w) := by
  let M : Bool → State := fun i => if i then ν else μ
  obtain ⟨Q,hQ,E,Z,w,hq,hf,_,he,hz,ho⟩ := marked_series_above M D b.scheme x.range.1 x.range.2
  exact marked_extension (D:=D) (E:=E) (b:=b) hq (fun t => Measurable.of_comap_le (hf t))
    (fun A => EventuallyEq.of_eq (he A).symm)
    x y (hz false) (hz true) (ho.mono fun _ hw => hw false true hle)

theorem pathwise_order {b : Fixed a} (x : SchemePath d b.scheme γ μ X u)
    (y : SchemePath d b.scheme γ ν Y v) (hle : μ.toMeasure ≤ ν.toMeasure) :
    ∀ᵐ w ∂P, ∀ t, (X t w).toMeasure ≤ (Y t w).toMeasure := by
  cases d with
  | white W => exact white_order (W:=W) (b:=b) x y hle
  | marked D => exact marked_order (D:=D) (b:=b) x y hle

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_order
#print axioms Unified.Local16.Strong.white_order
#check @Unified.Local16.Strong.marked_order
#print axioms Unified.Local16.Strong.marked_order
#check @Unified.Local16.Strong.pathwise_order
#print axioms Unified.Local16.Strong.pathwise_order
