import DotBias6.ThroughAPI
import Unified.BiasedShift.Adapter
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DotBias6
universe z u₁ u₂

variable {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ ξ d : ℝ} {S : Set ℝ} {X Y : Paths.Process Ω} {u y : Paths.Field Ω}
    {μ ν : FiniteMeasure ℝ} {Z : Driver P F α}
    {hξ : 0 < ξ} {hS : OrdConnected S} {hb : α < 2 → Bornology.IsBounded S}
    {hf : α = 2 → S = univ}

theorem exact_scheme_relative
    (h : BiasedShift.Range α γ) (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : α < 2 → Bornology.IsBounded S) (hf : α = 2 → S = univ) :
    BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y =
    fun t w z => relative S ξ γ X Y u y w t z := by
  funext t w z
  exact BiasedShift.relativeScheme_regularized h hξ hS hb hf

theorem window_scalar_tail
    (h : BiasedShift.Range α γ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    BiasedShift.OriginalScalarTail Z (Bias.law P (ratio X Y d) 2)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y)
      (DotBias6.tailFactor α) := by
  rw [exact_scheme_relative h hξ hS hb hf]
  cases Z with
  | white W =>
    intro r v σ H I B A l hr hv _ hs _ hz hi _ hB hA hl hClock hR G hG
    obtain ⟨p,lH,hi⟩ := hi
    exact white_scalar_real (W := W) (hξ := hξ) (hI := hS) (hB := hb) (hFull := hf)
      hx hy ho hd he p lH hr.le hv (fun w => (hs w).2)
      (fun w t => hz t w) (hi.mono fun _ hw t _ => hw t)
      hB hA hl hClock hR G hG
  | @marked a N =>
    intro r v σ H I B A l hr hv _ hs hp hz hi _ hB hA hl hClock hR G hG
    let g := fun z : Ω × Stable.Point => H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0
    have hu (z) : |g z| ≤ ‖H z.2.1 z.1 z.2.2.1‖ * max z.2.2.2 0 := by
      unfold g
      rw [abs_mul,Real.norm_eq_abs,abs_of_nonneg (le_max_right z.2.2.2 (0:ℝ))]
    exact marked_scalar_real (D := N) (hξ := hξ) (hI := hS) (hBd := hb) (hFull := hf)
      hx hy ho hd he hr.le hv (fun w => (hs w).2) hp (fun w t => hz t w) hu hi
      hB hA hl hClock hR G hG

theorem window_hilbert_tail
    (h : BiasedShift.Range α γ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    BiasedShift.OriginalHilbertTail.{z,u₁,u₂} Z (Bias.law P (ratio X Y d) 2)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y)
      (DotBias6.tailFactor α) := by
  rw [exact_scheme_relative h hξ hS hb hf]
  cases Z with
  | white W =>
    intro E ι _ _ _ _ _ _ _ b r v σ H I B A l hr hv _ hs hp hz hi hB hA hl hClock hR G hG
    exact white_hilbert_real (W := W) (hξ := hξ) (hI := hS) (hB := hb) (hFull := hf)
      hx hy ho hd he b hr.le hv hp (fun w t => hz t w) hi hB hA hl hClock hR G hG
  | @marked a N =>
    intro E ι _ _ _ _ _ _ _ b r v σ H I B A l hr hv _ hs hp hz hi hB hA hl hClock hR G hG
    exact marked_hilbert_real (D := N) (hξ := hξ) (hI := hS) (hBd := hb) (hFull := hf)
      hx hy ho hd he b hr.le hv (fun w => (hs w).2) hp (fun w t => hz t w) hi
      hB hA hl hClock hR G hG

theorem window_compensated_tail
    (h : BiasedShift.Range α γ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    BiasedShift.CompensatedTail Z (Bias.law P (ratio X Y d) 2)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y)
      (DotBias6.tailFactor α) :=
  BiasedShift.compensatedTail_of_original
    (window_scalar_tail h hx hy ho hd he)
    (window_hilbert_tail h hx hy ho hd he)

#print axioms window_scalar_tail
#print axioms window_hilbert_tail
#print axioms window_compensated_tail
end DotBias6
