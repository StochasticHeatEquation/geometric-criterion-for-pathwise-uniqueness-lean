import Unified.Laplace30.OrderOne
import Unified.Laplace30.OrderSides
import Unified.Laplace30.OrderMarkedSign
import ActualSites14

/-! Lift a single physical pass to the full Laplace inequalities and
correlation for any ordinary versions. In the marked case the two
original reading tasks constitute the only extra input to the pass. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
universe u
set_option maxHeartbeats 520000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω}
    {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F} {B : Fixed δ.val}
    {ok : Admissible δ.val γ}

/-- The original physical pass already gives all signs. -/
theorem RemainingPass.to_pair (r : RemainingPass T U d b a) : RemainingPair T U d b a := by
  cases d with
  | white => trivial
  | marked N => exact ⟨r.1,marked_sign N b a T⟩

theorem OneRealization.to_pair (r : OneRealization.{u} a T b) : OnePair.{u} a T b := by
  intro _
  obtain ⟨Λ,l,Q,ip,G,iG,jG,e,V,k,v⟩ := r
  let _ := l
  let _ := ip
  let _ := iG
  let _ := jG
  exact ⟨Λ,l,Q,ip,G,iG,jG,e,V,k,RemainingPass.to_pair (d:=e) v⟩

theorem physical_order (p : Physical d b γ U) (ht : 0 < T)
    (r : OneRealization.{u} a T b) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
      SchemePath d b.scheme γ (μ+ν) X x → SchemePath d b.scheme γ μ Y y →
      BorelCorrelation P T ν X Y :=
  laplace_order_one p ht r r.to_pair

theorem marked_pass_rows (r : MarkedRows N B ok U T) :
    RemainingPass T U (.marked N) B ok :=
  ⟨r,marked_local_actual N B ok T⟩

theorem marked_realization (p : Physical (.marked N) B γ U)
    (r : MarkedRows N B ok U T) : OneRealization.{u} ok T B :=
  ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,.marked N,U,p,marked_pass_rows r⟩

theorem tasks_realization (p : Physical (.marked N) B γ U)
    (line : LineTask N B ok T U) (mesh : MeshTask N B ok T) :
    OneRealization.{u} ok T B :=
  marked_realization p (rows_of_tasks line mesh)

/-- No comparison, Dynkin, ordering, heat moment, finite sign or
joint transfer is assumed. Both readings quantify over the same strip. -/
theorem marked_order_tasks (p : Physical (.marked N) B γ U) (ht : 0 < T)
    (line : LineTask N B ok T U) (mesh : MeshTask N B ok T) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ {μ ν : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω},
      SchemePath (.marked N) B.scheme γ (μ+ν) X x →
      SchemePath (.marked N) B.scheme γ μ Y y → BorelCorrelation P T ν X Y :=
  physical_order p ht (tasks_realization p line mesh)

end Unified.Laplace30.DualOrder
