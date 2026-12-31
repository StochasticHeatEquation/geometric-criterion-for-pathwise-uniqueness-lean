import Unified.Theory12.Transfer
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! The probabilistic implication uses any metric realization E of the
joint weak topology, with continuous projections to the two measures.
It does not construct lattice-pass or assume uniform integrability. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped BoundedContinuousFunction
namespace Unified.Theory12

def increment (g : ℝ →ᵇ ℝ) (X Y : FiniteMeasure ℝ) :=
  (∫ z, g z ∂(X : Measure ℝ)) - ∫ z, g z ∂(Y : Measure ℝ)

theorem increment_continuous {E : Type*} [TopologicalSpace E]
    (g : ℝ →ᵇ ℝ) {X Y : E → FiniteMeasure ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous (fun e => increment g (X e) (Y e)) := by
  rw [continuous_iff_continuousAt]
  intro e
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hX.tendsto e)) g).sub ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hY.tendsto e)) g)

theorem weak_pair_transfer {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) (g : ℝ →ᵇ ℝ) (ψ : FiniteMeasure ℝ →ᵇ ℝ)
    {X Y : E → FiniteMeasure ℝ} (hX : Continuous X) (hY : Continuous Y)
    {U : ℕ → Ω → E} {u : Ω → E} (hu : TendstoInMeasure P U atTop u)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ψ (Y (U n ω))) P)
    (hi : ∀ n, Integrable (fun ω =>
      increment g (X (U n ω)) (Y (U n ω)) * ψ (Y (U n ω))) P)
    (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ increment g (X (U n ω)) (Y (U n ω)) * ψ (Y (U n ω)))
    (hfin : ∀ᶠ n in atTop,
      (∫ ω, increment g (X (U n ω)) (Y (U n ω)) * ψ (Y (U n ω)) ∂P) ≤
        factor n t ν g * ∫ ω, ψ (Y (U n ω)) ∂P) :
    Integrable (fun ω => increment g (X (u ω)) (Y (u ω)) * ψ (Y (u ω))) P ∧
    (∫ ω, increment g (X (u ω)) (Y (u ω)) * ψ (Y (u ω)) ∂P) ≤
      (∫ y, ∫ z, heatKernel t (z-y) * g z ∂volume ∂ν) * ∫ ω, ψ (Y (u ω)) ∂P := by
  obtain ⟨s, hs, hsu⟩ := hu.exists_seq_tendsto_ae
  have hc := ψ.continuous.comp hY
  have hv : Tendsto (fun n => ∫ ω, ψ (Y (U (s n) ω)) ∂P) atTop
      (𝓝 (∫ ω, ψ (Y (u ω)) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => hm _)
      ⟨‖ψ‖, Eventually.of_forall fun _ => ae_of_all _ fun _ => ψ.norm_coe_le_norm _⟩ ?_
    filter_upwards [hsu] with ω hw
    exact (hc.tendsto _).comp hw
  refine fatou_bound (F := fun n ω =>
    increment g (X (U (s n) ω)) (Y (U (s n) ω)) * ψ (Y (U (s n) ω)))
    (fun _ => hi _) (fun _ => hp _) ?_
    (((factor_limit ν ht g).comp hs.tendsto_atTop).mul hv) (hs.tendsto_atTop.eventually hfin)
  filter_upwards [hsu] with ω hw
  exact (((increment_continuous g hX hY).tendsto _).comp hw).mul ((hc.tendsto _).comp hw)

end Unified.Theory12
