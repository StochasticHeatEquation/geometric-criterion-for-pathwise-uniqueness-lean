import Unified.Theory08.WeakIntegratedPositive
import Group12Main.SumSpectral

/-! At γ = 1/α the existing branching theorem constructs the
witness before either solution is selected. -/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open SHEClosed.Joint (scaling)
open SHEUnified.Group12 (PaperWitness equality_witness)

/-- The Gaussian branching endpoint, with the order of choices explicit. -/
theorem white_integrated_positive_endpoint :
    ∃ H ρ Φ G, PaperWitness.{z} 2 (1/2) H ρ Φ G ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧
    ∀ {μ : FiniteMeasure ℝ}, μ ≠ 0 →
      ∀ {S : Type w} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {B : Filtration ℝ≥0 ms} [B.IsRightContinuous] [B.IsComplete Q]
        {A D : Paths.Process S} {f g : Paths.Field S} {W : WhiteNoise Q B},
        Gaussian.WeakSolution W (1/2) μ A f →
        Gaussian.WeakSolution W (1/2) μ D g →
        IntegratedPositiveError Q B A D f g (scaling 2 (1/2)) ρ := by
  obtain ⟨H,r,L,V,q,_⟩ := equality_witness.{z} (α:=2) (by constructor <;> norm_num)
  refine ⟨H,r,L,V,q,(Unified.QuantZoom.paper_common q).1,?_⟩
  intro μ hm S ms Q iq B rc cp A D f g W x y
  exact white_weak_integrated_positive_error q hm x y

/-- The marked-noise branching endpoint for every 1 < α < 2. -/
theorem jump_integrated_positive_endpoint (δ : Stable.Index) :
    ∃ H ρ Φ G, PaperWitness.{z} δ.val (1/δ.val) H ρ Φ G ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧
    ∀ {μ : FiniteMeasure ℝ}, μ ≠ 0 →
      ∀ {S : Type w} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {B : Filtration ℝ≥0 ms} [B.IsRightContinuous] [B.IsComplete Q]
        {A D : Paths.Process S} {f g : Paths.Field S} {N : Stable.MarkedPRM δ Q B},
        Stable.LocalWeakSolution N (1/δ.val) μ A f →
        Stable.LocalWeakSolution N (1/δ.val) μ D g →
        IntegratedPositiveError Q B A D f g (scaling δ.val (1/δ.val)) ρ := by
  obtain ⟨H,r,L,V,q,_⟩ := equality_witness.{z} (α:=δ.val) ⟨δ.property.1,δ.property.2.le⟩
  refine ⟨H,r,L,V,q,(Unified.QuantZoom.paper_common q).1,?_⟩
  intro μ hm S ms Q iq B rc cp A D f g N x y
  exact jump_weak_integrated_positive_error q hm x y

end Unified.Theory08
