import Unified.Local18.WindowLaplace
import Unified.Local18.SliceTime

/-! Only the spatial decomposition is left in this window input.
The two slice integrability conditions and all countably many tests
are produced on the original solution, for any given observation grid. -/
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

def WindowSplit (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a b R d j C : ℝ) (g : HeatGrid) : Prop :=
  ∀ n, let I := Ioc 0 (stepTime n / 2)
       let Z := ∫ s in I, fullSlice P X a b R d j C g n s
       ∃ V : Measure (ℝ × ℝ),
         (∀ᵐ z ∂V, 0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n) ∧
         Integrable (fun z => windowHeat (heatWindow a b R n) z.1 z.2) V ∧
         (∫ z, windowHeat (heatWindow a b R n) z.1 z.2 ∂V) ≤ Z ∧
         (∫ s in I, slice P X a b R d j C g n s) ≤
           (∫ z, nearField X u a b R n z ∂nearLaw P X a b R d j C g n) + farMean a b R n V

variable [F.IsComplete P] [F.IsRightContinuous]

theorem window_probes (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) {C : ℝ} (hc : 0 < C) (g : HeatGrid) (n i : ℕ) :
    let d := p.a-p.j
    let l := probe (barrier d p.j C n) i
    LaplaceTest (P.restrict (lives X a b R d p.j C g n)) (backwardWindow X a b R n)
      (windowDrift X u a b R (d+p.j) p.j n l) (stepTime n/2).toNNReal l (d+p.j) := by
  dsimp only
  rw [sub_add_cancel]
  apply window_laplace h a b R n _ (lives_meas h.paths.adapted a b R _ _ _ g n)
  have := barrier_pos hc (p.a-p.j) p.j
  unfold probe barrier stepRatio
  positivity

theorem window_data_of_split (h : Evolution p P F (fun _ => μ) X u) (q : PoleMeans P F X)
    {a b R C : ℝ} {g : HeatGrid} (hc : 0 < C)
    (hs : WindowSplit P X u a b R (p.a-p.j) p.j C g) :
    WindowData P X u a b R (p.a-p.j) p.j C g := by
  intro n
  have k := slices_integrable q h.paths.adapted h.paths.cadlag h.paths.initial h.fixed
    a b R (p.a-p.j) p.j C g n
  exact ⟨window_probes h a b R hc g n,k.1,k.2,hs n⟩

end Unified.Local18
