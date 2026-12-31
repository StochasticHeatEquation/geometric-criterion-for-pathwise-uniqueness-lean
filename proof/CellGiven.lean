import CellReverse
import CellFullFlow

/-! cell-noise-sign-proof, statement SHA256
8c55086599fab7023614208723111476411ab4dba678acfa9764216c2ef57974.
The real grid equation and completed driving histories, on the given input.
The alpha < 2 branch is cell_noise_sign_prm in CellFullFlow. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight
namespace DotCM.Cells
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} (W : WhiteNoise P F) (M : Model S)

theorem cell_noise_sign_given (i : S) {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[aug P (W.rawFiltration a)] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ K)
    {x₀ : State S} (hp : 0 ≤ x₀)
    {Y : ℝ≥0 → Ω → State S} (h0 : ∀ᵐ ω ∂P, Y 0 ω = x₀)
    (ha : ∀ j t, Measurable[aug P (W.rawFiltration t)] (fun ω => Y t ω j))
    (hu : GaussianGridSolution P F (brownian W M) M.l M.e M.b 0 Y) :
    (∫ ω, D ω * (Real.sqrt 2 * W.value (cell M i a b) ω) * Ψ (Y v ω) ∂P) ≤ 0 := by
  obtain ⟨X,hm,hcont,he⟩ := path_factor W ha hu.cont
  have hx := grid_up W M ha hm hcont he (brownian_ae W M) hu
  refine cell_noise_sign_white W M i hab hbv hc hD hd hΨ hdec hb hp X (hm v) hx ?_
    (he.mono fun ω h => h v)
  have hm' : Measurable (pathRead W X 0) :=
    (hm 0).comp (input_meas W trivialLaw).fst
  rw [← (lift_unit W).map_eq]
  apply (ae_map_iff (lift_unit W).measurable.aemeasurable
    (measurableSet_eq_fun hm' (measurable_const (a:=x₀)))).mpr
  filter_upwards [he,h0] with ω h e
  exact (h 0).symm.trans e

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_given
#print axioms DotCM.Cells.cell_noise_sign_given
#check @DotCM.Cells.cell_noise_sign_prm
#print axioms DotCM.Cells.cell_noise_sign_prm
