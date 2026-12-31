import Dot03Bridge.Connect
import Unified.Local17.ZoomStart
import Unified.Local17.ZoomJumpEquation

/- Independent power route through the pinned transformed weak equations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Local17.Zoom Unified.Local18.Backward
open Unified.Local17.Physical (focus powerIndex)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {T : ℝ≥0} {γ β : ℝ} {B : ℝ → ℝ≥0∞}
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

theorem zoom_eq (T : ℝ≥0) (k x : ℝ) : zoomState T k x = focus T k x := by
  funext ν
  apply Subtype.ext
  rfl

theorem process_eq (T : ℝ≥0) (k x : ℝ) (X : Paths.Process Ω) :
    zoomProcess T k x X = process T k x X := by
  unfold zoomProcess process
  rw [zoom_eq]

def Result (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (μ : FiniteMeasure ℝ)
    (α γ β : ℝ) (B : ℝ → ℝ≥0∞) (ht : 0 < T) : Prop :=
  let k := powerIndex α γ
  let p := (1+α)/2
  let c := rate β ((B p).toReal^(1/p))
  0 < c ∧
  Measurable[(F T).prod (borel ℝ)] (Function.uncurry (finish X ht)) ∧
  (∀ᵐ ω ∂P, (X T ω).toMeasure = volume.withDensity (rho X ht ω)) ∧
  ∀ x : ℝ, let w := HeatStart.evolve μ T x; (∀ᵐ ω ∂P, Tendsto (fun s => Pinned.back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
    MeasurableSet[F T] (dropEvent X ht x (β*w)) ∧
    P.real (dropEvent X ht x (β*w)) ≤
      2 * Real.exp (-c * (w/(T:ℝ)^k)^(1-γ))

theorem power_white (src : UnitInput.{v} 2 γ B) (s : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) : Result P F X μ 2 γ β B ht := by
  have ha : (1:ℝ) < 2 := by norm_num
  refine bridge_of_unit (k := powerIndex 2 γ) (B := B)
    s.paths.adapted s.paths.initial
    (heat_of_path (d := .white W) (b := .power) (u := u) (γ := γ) (μ := μ) (original_white s))
    ?_ ha s.admissible.1 s.admissible.2 src.finite ht hb
  intro R hr x
  rw [process_eq,zoom_eq]
  exact src.unit (d := .white (noise W hr x)) (b := .power)
    (u := field R (powerIndex 2 γ) x u) (original_white (white_weak hr x s))

theorem power_marked (src : UnitInput.{v} δ.val γ B) (s : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) : Result P F X μ δ.val γ β B ht := by
  refine bridge_of_unit (k := powerIndex δ.val γ) (B := B)
    s.paths.adapted s.paths.initial
    (heat_of_path (d := .marked D) (b := .power) (u := u) (γ := γ) (μ := μ) (original_marked s))
    ?_ δ.property.1 s.admissible.1 s.admissible.2
    src.finite ht hb
  intro R hr x
  rw [process_eq,zoom_eq]
  exact src.unit (d := .marked (Jump.scaledPRM D hr x)) (b := .power)
    (u := field R (powerIndex δ.val γ) x u) (original_marked (Jump.local_weak hr x s))

end Dot03Bridge
#print Dot03Bridge.Result
#check Dot03Bridge.power_white
#print axioms Dot03Bridge.power_white
#check Dot03Bridge.power_marked
#print axioms Dot03Bridge.power_marked
