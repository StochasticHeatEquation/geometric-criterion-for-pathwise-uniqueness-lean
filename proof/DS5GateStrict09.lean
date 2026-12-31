import DS5GateGrid09
import L16StrictLayers
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open Unified.Local17.Physical (powerIndex focus moment)
open SHEUnified.PairFive.Repair
open SHEUnified.BoundaryFive
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Q H a K A h α γ L b C : ℝ}
  {p : Trial P F Q H a K A h} {N : ℕ} {X : Paths.Process Ω}

theorem nonzero {ν : FiniteMeasure ℝ} (hL : 0 < L) (hv : ν ∈ Local18.box L) : ν ≠ 0 := by
  have lo : L⁻¹ ≤ HeatStart.evolve ν 1 0 := ((Unified.DotTakeover.Zoom.box_iff ν L).mpr hv).1
  intro e
  apply (inv_pos.mpr hL).not_ge
  simpa [e,HeatStart.evolve] using lo

/-- The auxiliary strict-layer experiment starts at the actual pre-cut
    state. Its independent second driver is not the editing driver. -/
theorem strict_at_start (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hs : 1 < α*γ) (hL : 0 < L)
    (screen : Screen p X (powerIndex α γ) L b C N) :
    ∀ᵐ z ∂P, 0 < p.w z →
    let ν := focus h (powerIndex α γ) p.x (X (p.t-h.toNNReal) z)
    ν ≠ 0 ∧ ∀ δ : FiniteMeasure ℝ, δ ≠ 0 →
      moment δ 4 < 1 → moment δ 4 < moment ν 4 → LayerAt α γ ν δ := by
  filter_upwards [physical_start screen] with z hz hw
  have hn := nonzero hL (hz hw)
  exact ⟨hn,fun δ => strict_layers_actual ha hg hs _ δ hn⟩

#print axioms nonzero
#print axioms strict_at_start
end DS5.Gate09
