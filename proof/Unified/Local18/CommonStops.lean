import Unified.Local18.ShapeLimit

/-! The final assertion of common-shape-clock-stops. The cap t=T is
the manuscript stop. An extra cap t recovers the stopped integral
notation of Theory09. All window parameters are chosen after the
single path event. No restriction on initial densities is added. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Cuts
variable {Y : Clock.Trajectory} {T t : ℝ≥0} {j a : ℝ}


def CommonStops (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (j : ℝ) : Prop :=
  (∀ a : ℝ, 0 < a → ∀ T t : ℝ≥0,
    (∀ n : ℕ, IsStoppingTime F (shapeStop X u a j (n+1) T t)) ∧
      IsStoppingTime F (fun ω => (shapeLimit X u a j T t ω : WithTop ℝ≥0))) ∧
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (∀ᶠ n : ℕ in atTop, ∀ a : ℝ, ∀ t : ℝ≥0,
      shapeStop X u a j (n+1) T t ω =
        min ((min t T : ℝ≥0) : WithTop ℝ≥0) (floorStop (fun s => X s ω) a (n+1))) ∧
    ∀ a : ℝ, 0 < a → ∀ t : ℝ≥0,
      Monotone (fun n : ℕ => shapeStop X u a j (n+1) T t ω) ∧
      shapeLimit X u a j T t ω ≤ min t T ∧
      Tendsto (fun n : ℕ => shapeStop X u a j (n+1) T t ω) atTop
        (𝓝 (shapeLimit X u a j T t ω : WithTop ℝ≥0)) ∧
      (shapeLimit X u a j T t ω = min t T ∨ ∀ v ≥ shapeLimit X u a j T t ω, X v ω = 0)

variable [F.IsComplete P] [F.IsRightContinuous]

omit [IsProbabilityMeasure P] in
theorem common_stops {α : ℝ} (h : Paths.PathData P F α μ X u) (hj : 0 ≤ j)
    (clock : ∀ᵐ ω ∂P, ∀ T, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞)
    (sq : ∀ᵐ ω ∂P, ∀ T, MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ))
      2 (Clock.spaceTime T))
    (low : ∀ᵐ ω ∂P, ∀ T₀ T : ℝ≥0, T ≤ T₀ → ∀ a : ℝ, 0 < a →
      (∀ n, lowerCut (fun s => X s ω) T₀ a n ≤ T) → T = T₀ ∨ ∀ v ≥ T, X v ω = 0) :
    CommonStops P F X u j := by
  refine ⟨fun _ ha T t => ⟨fun n => shapeStop_time h ha j (n+1) T t,
    shape_limit_time h ha j T t⟩,?_⟩
  filter_upwards [h.cadlag,clock,sq,low] with ω hy hc hs hl T
  have red := shape_reduction h.predictable hj hy (hc T) (hs T)
  refine ⟨red,fun a ha t => ⟨shape_increasing ..,shape_limit_le ..,shape_tendsto ..,?_⟩⟩
  exact hl _ _ (shape_limit_le ..) a ha (lower_before_limit red a t)

theorem white_common_stops {γ : ℝ} {W : WhiteNoise P F}
    (h : Gaussian.Solution W γ μ X u) : CommonStops P F X u (2*γ) :=
  common_stops h.paths (by linarith [h.admissible.1]) h.global_clock
    (Conv.gaussian_l2 h) (white_lower_limit h)

theorem jump_common_stops {γ : ℝ} {b : Stable.Index} {D : Stable.MarkedPRM b P F}
    (h : Stable.LocalSolution D γ μ X u) : CommonStops P F X u (b.val*γ) := by
  have pb := zero_lt_one.trans b.property.1
  have pg := (div_pos zero_lt_one pb).trans_le h.admissible.1
  exact common_stops h.paths (mul_pos pb pg).le h.global_clock
    (Conv.stable_l2 h) (jump_lower_limit h)

end Unified.Local18
