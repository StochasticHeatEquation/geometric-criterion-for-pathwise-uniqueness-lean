import CellBrownian

/-! Original target cell-noise-sign-proof.
Statement SHA256 8c55086599fab7023614208723111476411ab4dba678acfa9764216c2ef57974.
The stable branch is proved separately in CellFullFlow. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight
namespace DotCM.Cells
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} (W : WhiteNoise P F) (M : Model S)

/-- The ordinary equation on a white record suffices. This uses no ordered
coupling, independent replacement of the input, or shifted equation. The
terminal observation of the given realization need only agree a.s. -/
theorem cell_noise_sign_white (i : S) {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[aug P (W.rawFiltration a)] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ K)
    {x₀ : State S} (hp : 0 ≤ x₀)
    (X : ℝ≥0 → NoiseRecord → State S) (hy : Measurable (X v))
    (hu : GaussianGridSolution (law W trivialLaw) (history W trivialLaw) (coordinate W M)
      M.l M.e M.b 0 (pathRead W X))
    (h0 : ∀ᵐ x ∂law W trivialLaw, pathRead W X 0 x = x₀)
    {Y : ℝ≥0 → Ω → State S} (he : ∀ᵐ ω ∂P, Y v ω = X v (totalWhite W ω)) :
    (∫ ω, D ω * (Real.sqrt 2 * W.value (cell M i a b) ω) * Ψ (Y v ω) ∂P) ≤ 0 := by
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (cell_noise_sign_gaussian W M i hab hbv hc hD hd hΨ hdec hb
      (fun j => actual_brownian W M j) (brownian_ae W M) hp X hy hu h0)
  filter_upwards [he] with ω h
  simp only [h]

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_white
#print axioms DotCM.Cells.cell_noise_sign_white

