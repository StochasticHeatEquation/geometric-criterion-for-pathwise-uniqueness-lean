import ClockMarked
import Unified.Laplace30.OrderRatePast

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {p : Unified.Theory11.Path I} {v : ℝ}

variable {W₀ : ℤ → ℝ}

variable {A : Set ℝ} {u : State (sites n)} {Z : Ω → Unified.Theory11.Path (sites n)}

open Unified.Laplace30.DualOrder.Site (original_rate_past)
open Unified.Theory13.DC30 (ForwardLocal cells)

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Exact physical density of the uncut compensated marked lattice. -/
theorem marked_rate_past_actual {x₀ : State (sites n)}
    {L : Model (sites n)} (hx : Forever L N (fun _ => 0) (fun _ => x₀) Z)
    (A : Set ℝ) (ξ γ : ℝ) (W₀ : ℤ → ℝ) :
    RatePast F (markedRate n A ξ γ α W₀ Z) :=
  original_rate_past hx (1/n) ξ γ α.val (zeroOutside (sites n) (activeSites n A)) W₀

theorem marked_forward_actual (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i) (v : ℝ) :
    Nonempty (ForwardLocal P F (sites n) (1/n) ξ γ α.val
      (zeroOutside (sites n) (activeSites n A)) W₀ v (cells (fun t ω => Z ω t))) :=
  marked_forward_of_past hn hξ hg hg' hu hx hw (marked_rate_past_actual hx _ _ _ _) v

theorem marked_dynkin_actual (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hv : b ≤ v) :
    let X := cells (fun t ω => Z ω t)
    (∫ t in Ioc a b, ∫ ω, Theory13.action (sites n) (1/n) α.val
      (zeroOutside (sites n) (activeSites n A)) (Theory13.exponent ξ γ α.val) (X t ω) W₀ ∂P) =
    (∫ ω, Theory13.laplace (sites n) (1/n) (X b ω) W₀ ∂P) -
      ∫ ω, Theory13.laplace (sites n) (1/n) (X a ω) W₀ ∂P :=
  marked_dynkin_of_past hn hξ hg hg' hu hx hw (marked_rate_past_actual hx _ _ _ _) h0 hab hv

/-- No constraints on the activity outside the finite index set. -/
theorem marked_forward_on_sites (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i)
    {e : ℤ → ℝ} (he : ∀ i : sites n, e i.val = activeSites n A i) (v : ℝ) :
    Nonempty (ForwardLocal P F (sites n) (1/n) ξ γ α.val e W₀ v
      (cells (fun t ω => Z ω t))) := by
  have eq : Theory13.DC30.logRate (sites n) (1/n) α.val e =
      Theory13.DC30.logRate (sites n) (1/n) α.val
        (zeroOutside (sites n) (activeSites n A)) := by
    funext C x w
    unfold Theory13.DC30.logRate
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [zeroOutside,dite_eq_left hi,← he]
  unfold ForwardLocal
  rw [eq]
  exact marked_forward_actual hn hξ hg hg' hu hx hw v

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_rate_past_actual
#print axioms Unified.Theory12.DC30.marked_rate_past_actual
#check Unified.Theory12.DC30.marked_forward_actual
#print axioms Unified.Theory12.DC30.marked_forward_actual
#check Unified.Theory12.DC30.marked_dynkin_actual
#print axioms Unified.Theory12.DC30.marked_dynkin_actual
#check Unified.Theory12.DC30.marked_forward_on_sites
#print axioms Unified.Theory12.DC30.marked_forward_on_sites
