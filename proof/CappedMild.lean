import MarkedCommon
import MarkedPass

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

abbrev JumpGrid (Ω : Type*) := (q : ℕ) → Ω → Unified.Theory11.Path (sites (q+2))

def jumpTerminal (X : JumpGrid Ω) (T : ℝ≥0) : Grids Ω := fun q ω => X q ω T

structure CappedMild (D : Stable.MarkedPRM a P F) (S : Strip) (μ : FiniteMeasure ℝ)
    (T : ℝ≥0) (A : Set ℝ) (ξ γ : ℝ) (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (U : Ω → FiniteMeasure ℝ) (k : ℕ) where
  Y : JumpGrid Ω
  capped : ∀ n, After (markedModel A (Nat.succ_pos (n+1)) hξ hg hg') D (fun _ => 0)
    (T+T) ((k:ℝ)+1) (fun _ => seed (n+2) μ) (Y n)
  f : ℝ≥0 → Ω → ℝ → ℝ
  u : ℕ → ℝ≥0 → Ω → ℝ → ℝ
  p : PredictableField F f
  pn : ∀ n, PredictableField F (u n)
  i : MemLp (frame T f) 2 (planeNoise P)
  j : ∀ n, MemLp (frame T (u n)) 2 (planeNoise P)
  continuum : FreeRow D S (show 0 < (k:ℝ)+1 by positivity) μ T (frame T f)
    (emit A ξ γ loc (frame T f))
  discrete : ∀ n, GridRow D S (show 0 < (k:ℝ)+1 by positivity) μ (n+2) T
    (frame T (u (n+1))) (emit A ξ γ (midpoint (n+2) ∘ loc) (frame T (u (n+1))))
  meshRead : ∀ n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, 
    observe g (cellMeasure (Nat.succ_pos (n+1)) (Y n ω T)) = factor (n+2) T μ g +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (grid_meas (n+1) T g) (grid_bound (n+1) T g)
        (coef_pred ha (midpoint_meas (n+2)) (pn (n+1)))
        (coef_mem ha hξ hg hg' (midpoint_meas (n+2)) (pn (n+1)) (j (n+1))) ω
  continuumRead : ∀ (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (U ω) = (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂μ) +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (line_meas T g) (line_bound T g) (coef_pred ha measurable_id p)
        (coef_mem ha hξ hg hg' measurable_id p i) ω

variable {A : Set ℝ} {ha : Convex ℝ A} {hξ : 0 < ξ} {hg : 0 ≤ γ} {hg' : γ ≤ 1}
    {μ : FiniteMeasure ℝ} {U : Ω → FiniteMeasure ℝ} {Z : JumpGrid Ω}

def OnMarkedGrids (N : MarkedPRM α P F) (A : Set ℝ) (hξ : 0 < ξ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (μ : FiniteMeasure ℝ) (Z : JumpGrid Ω) : Prop :=
  ∀ n, Forever (markedModel A (Nat.succ_pos (n+1)) hξ hg hg') N (fun _ => 0)
    (fun _ => seed (n+2) μ) (Z n)

theorem OnMarkedGrids.meas (h : OnMarkedGrids N A hξ hg hg' μ Z) (T : ℝ≥0) (n : ℕ) :
    Measurable (jumpTerminal Z T n) := ((h n T).adapted T).mono (F.le T) le_rfl

def CappedMild.lift (r : CappedMild N S μ T A ξ γ ha hξ hg hg' U k)
    (hS : ∀ n, CoversActive (markedModel A (Nat.succ_pos (n+1)) hξ hg hg') S T)
    (h : OnMarkedGrids N A hξ hg hg' μ Z) :
    MildCut N S μ T A ξ γ ha hξ hg hg' (jumpTerminal Z T) U k where
  f := r.f
  u := r.u
  p := r.p
  pn := r.pn
  i := r.i
  j := r.j
  continuum := r.continuum
  discrete := r.discrete
  meshRead := by
    intro n g
    filter_upwards [r.meshRead n g, cleared_path (h n T) (r.capped n) (hS n)]
      with ω hm hω hc
    unfold terminal jumpTerminal
    rw [hω hc T le_rfl]
    exact hm
  continuumRead := r.continuumRead

theorem marked_joint_capped {ι : Type*} [Countable ι] {μ₀ : ι → FiniteMeasure ℝ}
    {B : ι → JumpGrid Ω} {V : ι → Ω → FiniteMeasure ℝ}
    (hT : 0 < T)
    (hS : ∀ n, CoversActive (markedModel A (Nat.succ_pos (n+1)) hξ hg hg') S T)
    (hz : ∀ i, OnMarkedGrids N A hξ hg hg' (μ₀ i) (B i))
    (h : ∀ i k, Nonempty (CappedMild N S (μ₀ i) T A ξ γ ha hξ hg hg' (V i) k))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E}
    (hc : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (fun i => terminal (jumpTerminal (B i) T) n ω)) atTop
      (fun ω => ψ (fun i => V i ω)) :=
  joint_from_mild (D := N) (S := S) (μ₀ := fun i => (μ₀ i).toMeasure)
    (Z := fun i => jumpTerminal (B i) T) (ha := ha) (hξ := hξ) (hg := hg) (hg' := hg')
    (NNReal.coe_pos.mpr hT) (fun i k => (h i k).map fun r => r.lift hS (hz i))
    (fun i => (hz i).meas T) hc

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.OnMarkedGrids.meas
#print axioms Unified.Theory12.DC30.OnMarkedGrids.meas
#check Unified.Theory12.DC30.CappedMild.lift
#print axioms Unified.Theory12.DC30.CappedMild.lift
#check Unified.Theory12.DC30.marked_joint_capped
#print axioms Unified.Theory12.DC30.marked_joint_capped
