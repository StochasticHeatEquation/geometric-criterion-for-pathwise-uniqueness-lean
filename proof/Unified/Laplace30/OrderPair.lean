import Unified.Laplace30.OrderCell

/-! Fixed-time extension for arbitrary ordinary pairs, including distinct
versions of the processes at the same start. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
universe v
variable {α γ : ℝ}

def ContinuousPairs (α γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F α} {b : Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
    SchemePath d b.scheme γ (μ+ν) X u → SchemePath d b.scheme γ μ Y v →
    ∀ T : ℝ≥0, 0 < T → ContinuousCorrelation P T ν X Y

theorem heat_flip (T : ℝ≥0) (ν : State) (g : ℝ → ℝ) :
    heatValue T ν g = ∫ z, (∫ a, heatKernel T (z-a) * g a) ∂ν.toMeasure := by
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with a
  rw [← neg_sub z a,heatKernel_neg]

/-- The heat-mean and path hypotheses follow from the original paths.
The second use of the existence theorem is only for the increment ν. -/
theorem ordinary_order (a : Admissible α γ)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F α} {b : Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ (μ+ν) X u) (hy : SchemePath d b.scheme γ μ Y v)
    {T : ℝ≥0} (ht : 0 < T) (h : ContinuousCorrelation P T ν X Y) :
    BorelCorrelation P T ν X Y := by
  obtain ⟨U,hU⟩ := physical_exists d b a
  have heatX := (Local16.regularized_bounds (L:=d) (c:=b.scheme) hx
    (B:=(μ+ν).mass) le_rfl).1.heat.law
  have heatY := (Local16.regularized_bounds (L:=d) (c:=b.scheme) hy
    (B:=μ.mass) le_rfl).1.heat.law
  exact all_borel ht
    (Local16.Strong.path_equation (d:=d) (c:=b.scheme) hx).2.1.adapted
    (Local16.Strong.path_equation (d:=d) (c:=b.scheme) hy).2.1.adapted
    heatX heatY (hU.heat ν)
    (Local16.Strong.pathwise_order (d:=d) (b:=b) hy hx (Measure.le_add_right le_rfl)) h

theorem laplace_order_corr (a : Admissible α γ) (c : ContinuousPairs.{v} α γ)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F α} {b : Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ (μ+ν) X u) (hy : SchemePath d b.scheme γ μ Y v)
    (T : ℝ≥0) (ht : 0 < T)
    (g : ℝ → ℝ) (mg : Measurable g) (ng : ∀ x, 0 ≤ g x) (bg : ∃ B, ∀ x, g x ≤ B)
    (ψ : State → ℝ) (mψ : Measurable ψ) (nψ : ∀ x, 0 ≤ ψ x) (bψ : ∃ B, ∀ x, ψ x ≤ B)
    (dψ : ∀ x y : State, y.toMeasure ≤ x.toMeasure → ψ x ≤ ψ y) :
    (∫ w, (∫ z, g z ∂((X T w).toMeasure - (Y T w).toMeasure)) * ψ (Y T w) ∂P) ≤
      (∫ z, (∫ a, heatKernel T (z-a) * g a) ∂ν.toMeasure) * ∫ w, ψ (Y T w) ∂P := by
  rw [← heat_flip]
  exact (ordinary_order a hx hy ht (c hx hy T ht) g mg ng bg ψ mψ nψ bψ dψ).2

end Unified.Laplace30.DualOrder
