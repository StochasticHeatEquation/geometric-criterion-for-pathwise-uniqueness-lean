import Unified.Laplace30.OrderPhysical

/-! Continuous tests for the short-time product input. Only three
terminal probe limits are used at a time. The two ordinary starts share
the prescribed white or marked driver. The independent object appears
only in the finite dual comparison. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder

open Local16 (SchemePath)
open Local16.ClockRoot (Driver)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {α γ : ℝ} {d : Driver P F α} {b : Fixed α}
    {U : State → Paths.Process Ω} {Y : GridFamily Ω}

/-- All continuous bounded nonnegative tests and all starts. No spatial
Borel extension, correlation of forward increments or mass lower bound. -/
theorem Physical.product (h : Physical d b γ U)
    (a : Admissible α γ) (ht : 0 < T)
    (hp : GridPass P U T Y)
    (hc : GridComparison P b a.lower a.upper a.power a.sub T Y)
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ L) :
    Multiplies (value (laws P U T) f) := by
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf L
    (fun x => (Real.norm_of_nonneg (hf x)).le.trans (hb x))
  intro μ ν
  have lim := continuous_test_limit ht hp h.heat g hf
  refine le_of_tendsto_of_tendsto' ((lim μ).mul (lim ν)) (lim (μ+ν)) ?_
  intro k
  have H := Lattice.lattice_dual_proof (mesh_pos k) b.pos a.lower a.upper a.power
    a.sub ht (activity b.A k) (activity_binary b.A k) (cellTest k g hf) (Y k)
    (hp.positive k) (hc k (cellTest k g hf))
  have eq : start k (μ+ν) = start k μ + start k ν := cells_add _ _ _ _
  rw [eq]
  exact H.2 _ (start_nonneg k μ) _ (start_nonneg k ν)

/-- Realization of the exact terminal family used in short_actual_fixed.
The process realizing each start may differ from that of lattice-pass. -/
theorem product_realized (K : ℝ≥0 → Terminal)
    (realized : ∀ μ : State, ∃ (X : Paths.Process Ω) (u : Paths.Field Ω),
      SchemePath d b.scheme γ μ X u ∧ ∀ t, P.map (X t) = K t μ)
    (a : Admissible α γ) (ht : 0 < T)
    (h : Physical d b γ U) (hp : GridPass P U T Y)
    (hc : GridComparison P b a.lower a.upper a.power a.sub T Y)
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ L) :
    Multiplies (value (K T) f) := by
  choose X u hu he using realized
  have hX : Physical d b γ X := fun μ => ⟨u μ,hu μ⟩
  have eq : laws P U T = K T := (h.law_eq hX T).trans (funext fun μ => he μ T)
  rw [← eq]
  exact h.product a ht hp hc cf hf hb

end Unified.Laplace30.DualOrder
