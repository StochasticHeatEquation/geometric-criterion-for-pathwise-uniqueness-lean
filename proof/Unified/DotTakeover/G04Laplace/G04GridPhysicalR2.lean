import Unified.DotTakeover.G04Laplace.G04GridActualR5
import Unified.DotTakeover.G04Laplace.G04GridRateR3
import Unified.DotTakeover.G04Laplace.G04GridDualRateR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Weights

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {V : Paths.Process E} {v : Paths.Field E} {η : E → WithTop ℝ≥0} {J : E → List Hit}
    {α γ ε L C : ℝ} {T s t p q : ℝ≥0} {W : Iterate.Family} {μ : Iterate.Space}
    {b : Branch} {f₀ : ℝ → ℝ}

/-- Exact physical pair of generator payments on a reflected two-time cell. -/
theorem actual_physical_grid_cell (D : Driving Q G b)
    (hw : GlobalLaw α (b.drift ε) W)
    (he : EvolutionOn Q G μ W α ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J α γ b ε L C T)
    (hX : Adapted F X) (hst : s ≤ t) (htT : t ≤ T) (hpq : p ≤ q)
    (hDelta : (q:ℝ)-p = (t:ℝ)-s) (h : ℝ) (hh : 0 < h)
    (hF : ∀ ν, (∫⁻ ω in B, laplacePair h (X q ω) ν ∂P) =
      (∫⁻ ω in B, laplacePair (h+(q:ℝ)-p) (X p ω) ν ∂P) +
      physicalForwardPayment (P:=P) α (α*γ) X u p q B h ν) :
    let σ := first η T α v C
    stateExpectation P Q B (aliveEvent σ s) h (X q) (V s) +
      (∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h (X p ω) ∂P) =
      stateExpectation P Q B (aliveEvent σ t) h (X p) (V t) +
      crossingPayment P Q B h (X p) V σ T s t +
      (∫⁻ ζ in aliveEvent σ s, physicalForwardPayment (P:=P) α (α*γ) X u p q B h (V s ζ) ∂Q) := by
  intro σ
  have hr := ho.raw.stopped
  have hA : MeasurableSet (aliveEvent σ s) := G.le s _ (aliveEvent_meas hr.stopping s)
  have hbal := actual_grid_cell D hw he ho hX hst htT hpq hDelta h hh
    (physicalForwardPayment (P:=P) α (α*γ) X u p q B h) hF
  have hde : (∫⁻ ω in B, dualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h hh (X p ω) ∂P) =
      ∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h (X p ω) ∂P :=
    lintegral_congr fun ω => dualPayment_physical hr.paths hA h hh (X p ω)
  change _ + (∫⁻ ω in B, dualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h hh (X p ω) ∂P) = _ at hbal
  rw [hde] at hbal
  exact hbal

theorem stable_physical_grid_cell {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw a.val (b.drift ε) W)
    (he : EvolutionOn Q G μ W a.val ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J a.val γ b ε L C T)
    (hst : s ≤ t) (htT : t ≤ T) (hpq : p ≤ q) (hB : MeasurableSet[F p] B)
    (hDelta : (q:ℝ)-p = (t:ℝ)-s) (h : ℝ) (hh : 0 < h) :
    let σ := first η T a.val v C
    stateExpectation P Q B (aliveEvent σ s) h (X q) (V s) +
      (∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε a.val V v σ T s t (aliveEvent σ s) h (X p ω) ∂P) =
      stateExpectation P Q B (aliveEvent σ t) h (X p) (V t) +
      crossingPayment P Q B h (X p) V σ T s t +
      (∫⁻ ζ in aliveEvent σ s, physicalForwardPayment (P:=P) a.val (a.val*γ) X u p q B h (V s ζ) ∂Q) := by
  apply actual_physical_grid_cell D hw he ho hx.paths.adapted hst htT hpq hDelta h hh
  intro ν
  have hg := stable_smoothed_cell hx hpq hB h hh ν
  rw [stablePayment_physical hx h hh ν] at hg
  exact hg

theorem gaussian_physical_grid_cell {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw 2 (b.drift ε) W)
    (he : EvolutionOn Q G μ W 2 ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J 2 γ b ε L C T)
    (hst : s ≤ t) (htT : t ≤ T) (hpq : p ≤ q) (hB : MeasurableSet[F p] B)
    (hDelta : (q:ℝ)-p = (t:ℝ)-s) (h : ℝ) (hh : 0 < h) :
    let σ := first η T 2 v C
    stateExpectation P Q B (aliveEvent σ s) h (X q) (V s) +
      (∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε 2 V v σ T s t (aliveEvent σ s) h (X p ω) ∂P) =
      stateExpectation P Q B (aliveEvent σ t) h (X p) (V t) +
      crossingPayment P Q B h (X p) V σ T s t +
      (∫⁻ ζ in aliveEvent σ s, physicalForwardPayment (P:=P) 2 (2*γ) X u p q B h (V s ζ) ∂Q) := by
  apply actual_physical_grid_cell D hw he ho hx.paths.adapted hst htT hpq hDelta h hh
  intro ν
  have hg := gaussian_smoothed_cell hx hpq hB h hh ν
  rw [gaussianPayment_physical hx h hh ν] at hg
  exact hg

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_physical_grid_cell
#print axioms G04.Dual.Grid.stable_physical_grid_cell
#print axioms G04.Dual.Grid.gaussian_physical_grid_cell
