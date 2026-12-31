import Unified.BiasedShift.Adapter
import DotBias6.ThroughAPI

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

universe u v w
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α γ ξ : ℝ} {d : Driver P F α} {hξ : 0 < ξ} {U : Set ℝ}
  {hord : OrdConnected U} {hBd : α < 2 → Bornology.IsBounded U} {hFull : α = 2 → U = univ}
  {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {m : ℝ}

theorem tailBudget_eq_l28 (α l B A : ℝ) : DotBias6.budget α l B A = tailBudget α l B A := rfl

theorem regularized_scalarTail_actual (h : Range α γ)
    (hx : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ μ X u)
    (hy : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hm : 0 < m) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=m) :
    OriginalScalarTail d (Bias.law P (ratio X Y m) 2)
      (relativeScheme (.regularized ξ hξ U hord hBd hFull) γ X Y u v) (DotBias6.tailFactor α) := by
  have hR : relativeScheme (.regularized ξ hξ U hord hBd hFull) γ X Y u v =
      fun t ω y => Unified.Local16.relative U ξ γ X Y u v ω t y := by
    funext t ω y
    exact relativeScheme_regularized h hξ hord hBd hFull
  rw [hR]
  unfold OriginalScalarTail
  intro r T σ H I B A l hr hT hσ hσle hH hsup hI hzero hB hA hl hclock hrel G hG
  have ho' : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) :=
    ho.mono fun ω hw t _ => hw t
  cases d with
  | white W =>
    obtain ⟨pred,loc,hI⟩ := hI
    have hi : ∀ᵐ ω ∂P, ∀ t ∈ Icc r T, I t ω = Real.sqrt 2 * localIntegral W pred loc t ω :=
      hI.mono fun ω hw t _ => hw t
    have hh := DotBias6.white_scalar_real (T:=2) (X:=X) (Y:=Y) (H:=H) (r:=r) (V:=T)
      hx hy ho' hm he pred loc hr.le hT (fun ω => (hσle ω).2)
      (fun ω t y ht => hsup t ω y ht) hi hB hA hl hclock hrel G hG
    simpa only [tailBudget_eq_l28] using hh
  | marked D =>
    have hu : ∀ z : Ω × Unified.Stable.Point,
        |H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0| ≤ ‖H z.2.1 z.1 z.2.2.1‖ * max z.2.2.2 0 := by
      intro z
      rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ max z.2.2.2 0 from le_max_right _ _),Real.norm_eq_abs]
    have hh := DotBias6.marked_scalar_real (T:=2) (X:=X) (Y:=Y) (H:=H) (r:=r) (v:=T)
      hx hy ho' hm he hr.le hT (fun ω => (hσle ω).2) hH
      (fun ω t y ht => hsup t ω y ht) hu hI hB hA hl hclock hrel G hG
    simpa only [tailBudget_eq_l28] using hh

theorem regularized_hilbertTail_actual (h : Range α γ)
    (hx : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ μ X u)
    (hy : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hm : 0 < m) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=m) :
    OriginalHilbertTail.{u,v,w} d (Bias.law P (ratio X Y m) 2)
      (relativeScheme (.regularized ξ hξ U hord hBd hFull) γ X Y u v) (DotBias6.tailFactor α) := by
  have hR : relativeScheme (.regularized ξ hξ U hord hBd hFull) γ X Y u v =
      fun t ω y => Unified.Local16.relative U ξ γ X Y u v ω t y := by
    funext t ω y
    exact relativeScheme_regularized h hξ hord hBd hFull
  rw [hR]
  unfold OriginalHilbertTail
  intro E ι _ _ _ _ _ _ _ b r T σ H N B A l hr hT hσ hσle hH hsup hI hB hA hl hclock hrel G hG
  have ho' : ∀ᵐ ω ∂P, ∀ t ≤ (2:ℝ≥0), (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) :=
    ho.mono fun ω hw t _ => hw t
  cases d with
  | white W =>
    have hh := DotBias6.white_hilbert_real (T:=2) (X:=X) (Y:=Y) (K:=H) (N:=N) (r:=r) (V:=T) (b:=σ)
      hx hy ho' hm he b hr.le hT hH
      (fun ω t y ht => hsup t ω y ht) hI hB hA hl hclock hrel G hG
    simpa only [tailBudget_eq_l28] using hh
  | marked D =>
    have hh := DotBias6.marked_hilbert_real (T:=2) (X:=X) (Y:=Y) (H:=H) (N:=N) (r:=r) (v:=T)
      hx hy ho' hm he b hr.le hT (fun ω => (hσle ω).2) hH
      (fun ω t y ht => hsup t ω y ht) hI hB hA hl hclock hrel G hG
    simpa only [tailBudget_eq_l28] using hh

theorem regularized_compensatedTail_actual (h : Range α γ)
    (hx : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ μ X u)
    (hy : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hm : 0 < m) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=m) :
    CompensatedTail d (Bias.law P (ratio X Y m) 2)
      (relativeScheme (.regularized ξ hξ U hord hBd hFull) γ X Y u v) (DotBias6.tailFactor α) :=
  compensatedTail_of_original (regularized_scalarTail_actual h hx hy ho hm he)
    (regularized_hilbertTail_actual h hx hy ho hm he)

end Unified.BiasedShift
#print axioms Unified.BiasedShift.regularized_scalarTail_actual
#print axioms Unified.BiasedShift.regularized_hilbertTail_actual
#print axioms Unified.BiasedShift.regularized_compensatedTail_actual
