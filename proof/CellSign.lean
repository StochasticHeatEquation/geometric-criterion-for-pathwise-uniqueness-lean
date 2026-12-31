import CellGiven
import CellIncrement

/-! Unified form of cell-noise-sign-proof on the project's original drivers.
The three definitions below expand to the completed past, the normalized
rectangle increment, and the ordinary grid equations on the same input. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11 SHEClosed.Actual.Tight SHEUnified.R4
namespace DotCM.Cells
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} {α : ℝ}

/-- The tag records only which original noise was supplied. -/
inductive CellDriver (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) : ℝ → Type u
  | white (W : SheTheorem.WhiteNoise P F) : CellDriver P F 2
  | marked {δ : Index} (N : MarkedPRM δ P F) : CellDriver P F δ.val

def drivingPast (d : CellDriver P F α) (a : ℝ≥0) : MeasurableSpace Ω :=
  match d with
  | .white W => aug P (W.rawFiltration a)
  | .marked N => aug P (MeasurableSpace.comap (oldMarks a ∘ N.N) inferInstance)

def rectangleNoise (d : CellDriver P F α) (M : Model S) (i : S) (a b : ℝ≥0) : Ω → ℝ :=
  match d with
  | .white W => fun ω => Real.sqrt 2 * W.value (cell M i a b) ω
  | .marked N => increment M i N a b b

def cellEquation (d : CellDriver P F α) (M : Model S) (x₀ : State S)
    (Y : ℝ≥0 → Ω → State S) : Prop :=
  match d with
  | .white W => (∀ᵐ ω ∂P, Y 0 ω = x₀) ∧
      (∀ j t, Measurable[aug P (W.rawFiltration t)] (fun ω => Y t ω j)) ∧
      GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 Y
  | .marked N => Forever M N (fun _ => 0) (fun _ => x₀) (fun ω t => Y t ω)

/-- All finite grids, all finite nonnegative initial vectors and all
1 < α ≤ 2. The bounded antitone payoff may be discontinuous or signed. -/
theorem cell_noise_sign (d : CellDriver P F α) (M : Model S) (i : S)
    {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[drivingPast d a] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ y, ‖Ψ y‖ ≤ K)
    {x₀ : State S} (hp : 0 ≤ x₀)
    {Y : ℝ≥0 → Ω → State S} (hy : cellEquation d M x₀ Y) :
    (∫ ω, D ω * rectangleNoise d M i a b ω * Ψ (Y v ω) ∂P) ≤ 0 := by
  cases d with
  | white W =>
    obtain ⟨h0,ha,hu⟩ := hy
    exact cell_noise_sign_given W M i hab hbv hc hD hd hΨ hdec hb hp h0 ha hu
  | marked N =>
    exact cell_noise_sign_jump M i N hab hbv hc hD hd hΨ hdec hb hp
      (X:=fun ω t => Y t ω) hy

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign
#print axioms DotCM.Cells.cell_noise_sign
