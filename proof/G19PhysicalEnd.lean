import G19PhysicalPull

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv

noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {V : Graph Ω Conv.Space} {S : Graph Ω ℝ}
    {K : Flow} {μ : Start Ω} {b u v' : Field Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {c : HilbertBasis ι ℝ ℝ}
    {A : Segment} {L : List (ℝ≥0 × Segment)}

/-- Native Gaussian branch. Neither field uniqueness nor a transport rule
is a hypothesis. A single null set works for all pairs of thresholds. -/
theorem gaussian {W : WhiteNoise P F}
    (d : Inputs P F C Cm Θ t T 2 μm μp bm bp Ym Yp Mm Mp)
    (noise : SameWhite W t T C Θ)
    (hm : Evolution A L P F t T (whiteGraph W Conv.basis t T) (whiteGraph W c t T) μm bm um Ym)
    (hp : Evolution A L P F t T (whiteGraph W Conv.basis t T) (whiteGraph W c t T) μp bp up Yp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag Cm Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  have rid := restrict_id (T:=T) P d.R.event
  have nid : SameWhite W t T C id := fun _ _ _ _ _ _ => ae_of_all _ fun _ _ => rfl
  exact both le_rfl d (white_det W Conv.basis) (white_det W c)
    (white_rule Conv.basis d.R noise) (white_rule c d.R noise)
    (white_rule Conv.basis rid nid) (white_rule c rid nid)
    (fun _ _ h k e f => white_unique W (stages A L) d.bpo h k e f) hm hp

end SHEUnified.Group19.Killed.Full
end
