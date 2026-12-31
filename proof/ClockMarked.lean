import ClockPaths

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

abbrev markedRate (n : ℕ) (A : Set ℝ) (ξ γ : ℝ) (α : Stable.Index)
    (W₀ : ℤ → ℝ) (Z : Ω → Unified.Theory11.Path (sites n)) (s : ℝ) (ω : Ω) : ℝ :=
  Theory13.DC30.logRate (sites n) (1/n) α.val (zeroOutside (sites n) (activeSites n A))
    (Theory13.exponent ξ γ α.val) (Theory13.DC30.cells (fun t ω => Z ω t) s ω) W₀

theorem marked_hi (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i) (v : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t => markedRate n A ξ γ α W₀ Z t ω) (Ioc 0 v) :=
  (cellRate_integrals hξ hg rfl hu hx hw).mono fun _ h => h.1 v

theorem marked_ht (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i) (v : ℝ) :
    let M := markedModel A hn hξ hg hg'.le
    let W := meshWeight M (fun i => W₀ i.val)
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 v,
      (∫ s in Ioc 0 t, markedRate n A ξ γ α W₀ Z s ω) =
        cellCharge α M Z W ω t.toNNReal -
          ∫ s in Ioc 0 t.toNNReal, cellForm W (heat M (Z ω s)) ∂Unified.Theory11.clock :=
  (cellRate_integrals hξ hg rfl hu hx hw).mono fun _ h t ht => h.2 t ht.1

theorem marked_forward_of_past (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i)
    (hp : RatePast F (markedRate n A ξ γ α W₀ Z)) (v : ℝ) :
    Nonempty (Theory13.DC30.ForwardLocal P F (sites n) (1/n) ξ γ α.val
      (zeroOutside (sites n) (activeSites n A)) W₀ v (Theory13.DC30.cells (fun t ω => Z ω t))) :=
  local_from_past hξ hg rfl hu hx hw hp v

theorem marked_dynkin_of_past (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ < 1) (hu : 0 ≤ u)
    (hx : Forever (markedModel A hn hξ hg hg'.le) N (fun _ => 0) (fun _ => u) Z)
    (hw : ∀ i ∈ sites n, 0 ≤ W₀ i)
    (hp : RatePast F (markedRate n A ξ γ α W₀ Z))
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hv : b ≤ v) :
    let X := Theory13.DC30.cells (fun t ω => Z ω t)
    (∫ t in Ioc a b, ∫ ω, Theory13.action (sites n) (1/n) α.val
      (zeroOutside (sites n) (activeSites n A)) (Theory13.exponent ξ γ α.val) (X t ω) W₀ ∂P) =
    (∫ ω, Theory13.laplace (sites n) (1/n) (X b ω) W₀ ∂P) -
      ∫ ω, Theory13.laplace (sites n) (1/n) (X a ω) W₀ ∂P := by
  obtain ⟨r⟩ := marked_forward_of_past hn hξ hg hg' hu hx hw hp v
  exact Theory13.DC30.marked_dynkin_of_local hn hξ hg hg' hu hx hw r h0 hab hv

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_hi
#print axioms Unified.Theory12.DC30.marked_hi
#check Unified.Theory12.DC30.marked_ht
#print axioms Unified.Theory12.DC30.marked_ht
#check Unified.Theory12.DC30.marked_forward_of_past
#print axioms Unified.Theory12.DC30.marked_forward_of_past
#check Unified.Theory12.DC30.marked_dynkin_of_past
#print axioms Unified.Theory12.DC30.marked_dynkin_of_past
