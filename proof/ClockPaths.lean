import ClockTime
import ClockMap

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

/-- The actual signed generator density on the zero-extended vectors. -/
def cellRate13 (M : Model I) (α : Stable.Index) (ξ γ : ℝ)
    (W₀ : ℤ → ℝ) (X : Ω → Unified.Theory11.Path I) (s : ℝ) (ω : Ω) : ℝ :=
  Theory13.DC30.logRate I M.l α.val (zeroOutside I M.e) (Theory13.exponent ξ γ α.val)
    (zeroOutside I (X ω s.toNNReal)) W₀

theorem rate_paths (hξ : 0 < ξ) (hg : 0 ≤ γ) (hb : M.b = sigma0 ξ γ)
    (ha : 0 ≤ a) (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hw : ∀ i ∈ I, 0 ≤ W₀ i) :
    ∀ᵐ ω ∂P, ∀ s, cellRate13 M α ξ γ W₀ X s ω =
      pathRate M α (fun i => W₀ i.val) (X ω s.toNNReal) := by
  filter_upwards [forever_order (isStoppingTime_const F 0) hx hx] with ω ho s
  exact cell_rate M α hξ hg hb ((ho le_rfl s.toNNReal bot_le).2 ha) hw

/-- The same event works simultaneously on all compact intervals. -/
theorem cellRate_integrals (hξ : 0 < ξ) (hg : 0 ≤ γ) (hb : M.b = sigma0 ξ γ)
    (ha : 0 ≤ a) (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hw : ∀ i ∈ I, 0 ≤ W₀ i) :
    let W := meshWeight M (fun i => W₀ i.val)
    let q := cellRate13 M α ξ γ W₀ X
    ∀ᵐ ω ∂P,
      (∀ v : ℝ, IntegrableOn (fun t => q t ω) (Ioc 0 v)) ∧
      ∀ t : ℝ, 0 ≤ t → (∫ s in Ioc 0 t, q s ω) =
        cellCharge α M X W ω t.toNNReal -
          ∫ s in Ioc 0 t.toNNReal, cellForm W (heat M (X ω s)) ∂Unified.Theory11.clock := by
  intro W q
  filter_upwards [rate_paths hξ hg hb ha hx hw] with ω he
  have hr : (fun t => q t ω) = fun t : ℝ =>
      pathRate M α (fun i => W₀ i.val) (X ω t.toNNReal) := funext he
  have hp := (hx 0).paths ω
  constructor
  · intro v
    rw [hr]
    exact rate_real_int M α _ hp v
  · intro t ht
    rw [hr]
    exact rate_real_identity M α (w := fun i => W₀ i.val) (fun i => hw i i.property)
      (X := X) (ω := ω) hp ht

theorem local_from_past (hξ : 0 < ξ) (hg : 0 ≤ γ) (hb : M.b = sigma0 ξ γ)
    (ha : 0 ≤ a) (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hw : ∀ i ∈ I, 0 ≤ W₀ i)
    (hp : RatePast F (cellRate13 M α ξ γ W₀ X)) (v : ℝ) :
    Nonempty (Theory13.DC30.ForwardLocal P F I M.l ξ γ α.val
      (zeroOutside I M.e) W₀ v (fun t ω => zeroOutside I (X ω t.toNNReal))) := by
  have h := cellRate_integrals hξ hg hb ha hx hw
  have r := weighted_local hx ha (weight_nn M (w := fun i => W₀ i.val) fun i => hw i i.property)
    (v := v) hp (h.mono fun _ h => h.1 v) (h.mono fun _ h t ht => h.2 t ht.1)
  unfold Theory13.DC30.ForwardLocal
  simp only [cell_laplace M]
  exact ⟨r⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.rate_paths
#print axioms Unified.Theory12.DC30.rate_paths
#check Unified.Theory12.DC30.cellRate_integrals
#print axioms Unified.Theory12.DC30.cellRate_integrals
#check Unified.Theory12.DC30.local_from_past
#print axioms Unified.Theory12.DC30.local_from_past

