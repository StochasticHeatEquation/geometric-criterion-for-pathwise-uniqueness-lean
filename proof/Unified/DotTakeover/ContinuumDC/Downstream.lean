import Unified.DotTakeover.ContinuumDC.Original
import Unified.Laplace30.BothBorel

/-! Conversion to the existing downstream continuous-correlation interface.
The mean of the ordered difference is derived from the original two
regularized equations. No heat law or expectation identity is an input. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : Driver P F a} {b : Fixed a}
    {μ ν : State} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    {v : ℝ≥0}

open Local18.Focus (variationState)

set_option maxHeartbeats 600000 in
theorem ordered_mean
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) :
    Integrable (fun ω => Laplace30.obs g (variationState (X v ω) (Y v ω))) P ∧
    (∫ ω, Laplace30.obs g (variationState (X v ω) (Y v ω)) ∂P) =
      ∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure := by
  have hX := (Local16.regularized_bounds (L:=d) (c:=b.scheme) (B:=(μ+ν).mass) hx le_rfl).1.heat.law
  have hY := (Local16.regularized_bounds (L:=d) (c:=b.scheme) (B:=μ.mass) hy le_rfl).1.heat.law
  have hZ := Local18.ordered_heat_law hX hY
    (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
    (fun t _ => (order_pair (d:=d) (b:=b) hx hy).mono fun _ hw => hw t)
  have e : variationState (μ+ν) μ = ν := Local18.variation_of_sum (by
    rw [FiniteMeasure.toMeasure_add, add_comm])
  rw [e] at hZ
  exact Local18.borel_mean hZ hv g.continuous.measurable hg
    (fun z => (le_abs_self (g z)).trans (g.norm_coe_le_norm z))

theorem continuous_correlation
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v) :
    Laplace30.ContinuousCorrelation P (fun ω => variationState (X v ω) (Y v ω)) (Y v) := by
  intro g hg ψ hc hn hb hd
  obtain ⟨B,hB⟩ := hb
  let Ψ := BoundedContinuousFunction.ofNormedAddCommGroup ψ hc B (fun η => by
    rw [Real.norm_of_nonneg (hn η)]
    exact hB η)
  have h := (continuum_pair hx hy hv g hg Ψ hn (fun η ρ hle => hd ρ η hle)).2.2
  rw [(ordered_mean hx hy hv g hg).2]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [order_pair hx hy] with ω hw
  have e := integral_add_measure
    (g.integrable (variationState (X v ω) (Y v ω)).toMeasure)
    (g.integrable (Y v ω).toMeasure)
  rw [← Local18.ordered_sum (hw v)] at e
  exact congrArg (fun z => z * ψ (Y v ω)) (eq_sub_iff_add_eq.mpr e.symm)

end Unified.Theory12.ContinuumDC
