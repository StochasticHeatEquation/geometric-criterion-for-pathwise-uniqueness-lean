import Dot03Bridge.Shift

open MeasureTheory ProbabilityTheory Filter Topology Set SheTheorem
open Unified Unified.Local16 Unified.Local18.Backward
open Unified.Local17.Physical (powerIndex)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge
universe v

/-- Quantify c and C before the filtered space, driver, coefficient, initial state,
solution, horizon and spatial pole. The same deterministic sequence works at all x. -/
def AllBridges (α γ β : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
      {d : ClockRoot.Driver P F α} {b : Scheme α},
    SchemePath d b γ μ X u → ∀ (T : ℝ≥0) (ht : 0 < T),
      (StrictMono (seq ht) ∧ (∀ n, seq ht n < T) ∧ Tendsto (seq ht) atTop (𝓝[<] T)) ∧
      (∀ ω x a, Tendsto (fun n => Pinned.back X T x (seq ht n) ω) atTop (𝓝 a) →
        finish X ht ω x = a) ∧
      (∀ ω x, (¬ ∃ a, Tendsto (fun n => Pinned.back X T x (seq ht n) ω) atTop (𝓝 a)) →
        finish X ht ω x = 0) ∧
      Measurable[(F T).prod (borel ℝ)] (Function.uncurry (finish X ht)) ∧
      (∀ᵐ ω ∂P, (X T ω).toMeasure = volume.withDensity (rho X ht ω)) ∧
      ∀ x : ℝ, let w := HeatStart.evolve μ T x;
        (∀ᵐ ω ∂P, Tendsto (fun s => Pinned.back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
        MeasurableSet[F T] (dropEvent X ht x (β*w)) ∧
        P.real (dropEvent X ht x (β*w)) ≤
          C * Real.exp (-c * (w/(T:ℝ)^(powerIndex α γ))^(1-γ))

theorem all_bridges {α γ β : ℝ} {B : ℝ → ℝ≥0∞}
    (src : UnitInput.{v} α γ B) (hb : β ∈ Ioo (0:ℝ) 1) :
    AllBridges.{v} α γ β := by
  let p := (1+α)/2
  refine ⟨rate β ((B p).toReal^(1/p)),2,rate_pos hb (by positivity),by norm_num,?_⟩
  intro Ω m P pr F cp rc X u μ d b path T ht
  have h := ScaleScheme.descent src (d := d) (b := b) (u := u) (μ := μ) path ht hb
  exact ⟨seq_spec ht,fun _ _ _ e => finish_eq X ht e,
    fun _ _ e => finish_failure X ht e,h.2⟩

end Dot03Bridge
end
#print Dot03Bridge.AllBridges
#print Dot03Bridge.dropEvent
#print Dot03Bridge.bridge
#print Dot03Bridge.rho
#check @Dot03Bridge.all_bridges
#print axioms Dot03Bridge.all_bridges
