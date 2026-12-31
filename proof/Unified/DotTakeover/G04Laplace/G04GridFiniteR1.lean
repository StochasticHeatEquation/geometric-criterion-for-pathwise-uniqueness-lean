import Unified.DotTakeover.G04Laplace.G04GridPhysicalR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {V : Paths.Process E} {v : Paths.Field E} {η : E → WithTop ℝ≥0} {J : E → List Hit}
    {α γ ε L C : ℝ} {T R r : ℝ≥0} {W : Iterate.Family} {μ : Iterate.Space}
    {b : Branch} {f₀ : ℝ → ℝ}

def gridState (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (R : ℝ≥0) (S : ℕ → ℝ≥0) (h : ℝ) (i : ℕ) :=
  stateExpectation P Q B (aliveEvent σ (S i)) h (X (R-S i)) (V (S i))

def gridForward (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (R : ℝ≥0)
    (S : ℕ → ℝ≥0) (α j h : ℝ) (i : ℕ) :=
  ∫⁻ ζ in aliveEvent σ (S i),
    physicalForwardPayment (P:=P) α j X u (R-S (i+1)) (R-S i) B h (V (S i) ζ) ∂Q

def gridDual (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (V : Paths.Process E) (v : Paths.Field E) (σ : E → WithTop ℝ≥0)
    (T R : ℝ≥0) (S : ℕ → ℝ≥0) (b : Branch) (α ε h : ℝ) (i : ℕ) :=
  ∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε α V v σ T (S i) (S (i+1)) (aliveEvent σ (S i))
    h (X (R-S (i+1)) ω) ∂P

def gridCross (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (V : Paths.Process E) (σ : E → WithTop ℝ≥0) (T R : ℝ≥0) (S : ℕ → ℝ≥0) (h : ℝ) (i : ℕ) :=
  crossingPayment P Q B h (X (R-S (i+1))) V σ T (S i) (S (i+1))

theorem grid_cross_budget {σ : E → WithTop ℝ≥0} (hσ : IsStoppingTime G σ)
    (S : ℕ → ℝ≥0) (hS : Monotone S) (h : ℝ) (n : ℕ) :
    Q (aliveEvent σ (S 0))ᶜ + (∑ i ∈ Finset.range n, gridCross P Q B X V σ T R S h i) ≤
      Q (aliveEvent σ (S n))ᶜ := by
  apply crossing_budget (A:=fun i => aliveEvent σ (S i))
    (fun i => G.le (S i) _ (aliveEvent_meas hσ (S i)))
    (fun i j hij => aliveEvent_antitone σ (hS hij))
  intro i hi
  exact crossingPayment_le h (X (R-S (i+1))) V σ T (S i) (S (i+1))

theorem reflected_delta (S : ℕ → ℝ≥0) (hS : Monotone S) {n : ℕ} (hSn : S n = T)
    (hRT : T ≤ R) {i : ℕ} (hi : i < n) :
    S i ≤ S (i+1) ∧ S (i+1) ≤ T ∧ R-S (i+1) ≤ R-S i ∧
      ((R-S i:ℝ≥0):ℝ)-((R-S (i+1):ℝ≥0):ℝ) = (S (i+1):ℝ)-S i := by
  have hs := hS (Nat.le_succ i)
  have ht : S (i+1) ≤ T := hSn ▸ hS (Nat.succ_le_of_lt hi)
  refine ⟨hs,ht,tsub_le_tsub_left hs R,?_⟩
  rw [NNReal.coe_sub (hs.trans (ht.trans hRT)),NNReal.coe_sub (ht.trans hRT)]
  ring

/-- Finite reflected grid identity on the true original stable forward
source and the true stopped dual, with neither generator interchange nor
endpoint probabilities posited as additional premises. -/
theorem stable_reflected_grid {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw a.val (b.drift ε) W)
    (he : EvolutionOn Q G μ W a.val ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J a.val γ b ε L C T)
    (hRT : T ≤ R) (hr : r ≤ R-T) (hB : MeasurableSet[F r] B)
    (n : ℕ) (S : ℕ → ℝ≥0) (hS : Monotone S) (hSn : S n = T)
    (h : ℝ) (hh : 0 < h) :
    let σ := first η T a.val v C
    gridState P Q B X V σ R S h 0 + (∑ i ∈ Finset.range n, gridDual P Q B X V v σ T R S b a.val ε h i) =
      gridState P Q B X V σ R S h n + (∑ i ∈ Finset.range n, gridCross P Q B X V σ T R S h i) +
      (∑ i ∈ Finset.range n, gridForward P Q B X u V σ R S a.val (a.val*γ) h i) := by
  intro σ
  apply finite_telescope
  intro i hi
  obtain ⟨hs,ht,hpq,hDelta⟩ := reflected_delta S hS hSn hRT hi
  have hB' : MeasurableSet[F (R-S (i+1))] B :=
    F.mono (hr.trans (tsub_le_tsub_left ht R)) _ hB
  exact stable_physical_grid_cell hx D hw he ho hs ht hpq hB' hDelta h hh

theorem gaussian_reflected_grid {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw 2 (b.drift ε) W)
    (he : EvolutionOn Q G μ W 2 ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J 2 γ b ε L C T)
    (hRT : T ≤ R) (hr : r ≤ R-T) (hB : MeasurableSet[F r] B)
    (n : ℕ) (S : ℕ → ℝ≥0) (hS : Monotone S) (hSn : S n = T)
    (h : ℝ) (hh : 0 < h) :
    let σ := first η T 2 v C
    gridState P Q B X V σ R S h 0 + (∑ i ∈ Finset.range n, gridDual P Q B X V v σ T R S b 2 ε h i) =
      gridState P Q B X V σ R S h n + (∑ i ∈ Finset.range n, gridCross P Q B X V σ T R S h i) +
      (∑ i ∈ Finset.range n, gridForward P Q B X u V σ R S 2 (2*γ) h i) := by
  intro σ
  apply finite_telescope
  intro i hi
  obtain ⟨hs,ht,hpq,hDelta⟩ := reflected_delta S hS hSn hRT hi
  have hB' : MeasurableSet[F (R-S (i+1))] B :=
    F.mono (hr.trans (tsub_le_tsub_left ht R)) _ hB
  exact gaussian_physical_grid_cell hx D hw he ho hs ht hpq hB' hDelta h hh

end G04.Dual.Grid
#print axioms G04.Dual.Grid.grid_cross_budget
#print axioms G04.Dual.Grid.reflected_delta
#print axioms G04.Dual.Grid.stable_reflected_grid
#print axioms G04.Dual.Grid.gaussian_reflected_grid
