import Unified.DotTakeover.GroupSegmentMatched
import Unified.BiasedShift.Adapter
import DotBias6.ThroughAPI

/- The four inputs are the actual scalar and Hilbert integrals on the
   two original drivers. Order is used only through the terminal tilt. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open Unified.Local17.Physical (FM)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ ξ d : ℝ} {S : Set ℝ} {X Y : Paths.Process Ω} {u y : Paths.Field Ω}
    {μ ν : FM} {Z : Driver P F a}

theorem real_tail_through_two (h : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S) (hb : a < 2 → Bornology.IsBounded S)
    (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y)
      (DotBias6.tailFactor a) := by
  rw [← relative_scheme h hξ hS hb hf]
  apply BiasedShift.compensatedTail_of_original
  · intro r V σ H I B A l hr hv _ hs hp hz hi _ hb' ha hl hB hA G hG
    have hσ : ∀ ω, σ ω ≤ V := fun ω => (hs ω).2
    have hsup : ∀ ω t x, t ∉ Ioc r (σ ω) → H t ω x = 0 := fun ω t x => hz t ω x
    cases Z with
    | white W =>
      obtain ⟨p,lH,hi⟩ := hi
      exact DotBias6.white_scalar_real (W:=W) (hξ:=hξ) (hI:=hS) (hB:=hb) (hFull:=hf)
        (γ:=γ) (u:=u) (v:=y) (μ:=μ) (ν:=ν) hx hy ho hd he p lH hr.le hv hσ hsup
        (hi.mono fun _ hw t _ => hw t) hb' ha hl hB hA G hG
    | marked N =>
      exact DotBias6.marked_scalar_real (D:=N) (hξ:=hξ) (hI:=hS) (hBd:=hb) (hFull:=hf)
        (γ:=γ) (u:=u) (w:=y) (μ:=μ) (ν:=ν)
        (g:=fun z => H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0)
        hx hy ho hd he hr.le hv hσ hp hsup
        (fun z => by rw [abs_mul,abs_of_nonneg (le_max_right z.2.2.2 (0:ℝ)),Real.norm_eq_abs])
        hi hb' ha hl hB hA G hG
  · intro E ι _ _ _ _ _ _ _ basis r V σ H N B A l hr hv _ hs hp hz hi hb' ha hl hB hA G hG
    have hσ : ∀ ω, σ ω ≤ V := fun ω => (hs ω).2
    have hsup : ∀ ω t x, t ∉ Ioc r (σ ω) → H t ω x = 0 := fun ω t x => hz t ω x
    cases Z with
    | white W =>
      exact DotBias6.white_hilbert_real (W:=W) (hξ:=hξ) (hI:=hS) (hB:=hb) (hFull:=hf)
        (γ:=γ) (u:=u) (v:=y) (μ:=μ) (ν:=ν) hx hy ho hd he basis hr.le hv hp hsup hi
        hb' ha hl hB hA G hG
    | marked D =>
      exact DotBias6.marked_hilbert_real (D:=D) (hξ:=hξ) (hI:=hS) (hBd:=hb) (hFull:=hf)
        (γ:=γ) (u:=u) (w:=y) (μ:=μ) (ν:=ν) hx hy ho hd he basis hr.le hv hσ hp hsup hi
        hb' ha hl hB hA G hG

end Unified.DotTakeover.Segment
