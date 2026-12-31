import Unified.DotTakeover.G04Laplace.G04FixedCrossR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} [F.IsComplete P] [F.IsRightContinuous]
    [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {V : Paths.Process E} {v : Paths.Field E}
    {η : E → WithTop ℝ≥0} {R T r : ℝ≥0} {B : Set Ω}
    {q L h γ ε C : ℝ} {b : Branch} {f₀ : ℝ → ℝ} {J : E → List Hit}
    {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} {W : Iterate.Family}

theorem actual_stable_fixed_compare {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw a.val (b.drift ε) W)
    (he : EvolutionOn Q G μ W a.val ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J a.val γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hr : r ≤ R-T) (hB : MeasurableSet[F r] B)
    (hh : 0 < h) (hh1 : h < 1) (hq : b.index < q) (hqα : q < a.val) :
    let σ := first η T a.val v C
    let A₀ := stateExpectation P Q B univ h (X R) (V 0)
    let A₁ := stateExpectation P Q B (aliveEvent σ T) h (X (R-T)) (V T)
    let D' := ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ a.val v σ T ζ ∂Q
    let F' := ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R a.val b.index h s
    A₀+D' ≤ A₁+F'+Q (aliveEvent σ T)ᶜ ∧ A₁+F' ≤ A₀+D' := by
  intro σ A₀ A₁ D' F'
  have hD := actual_stable_dual_fixedLag hx ho hT hTR hh hh1 hq hqα hB
  have hF := actual_stable_forward_fixedLag (B:=B) hx ho hT hTR hh hq hqα
  apply grid_limit_crossing_bound ho.stop hD hF
  intro n
  simpa only [← ho.raw.index] using stable_reflected_grid hx D hw he ho hTR.le hr hB
    (n+1) (mesh T n) (mesh_mono T n) (mesh_end T n) h hh

theorem actual_gaussian_fixed_compare {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (D : Driving Q G b)
    (hw : GlobalLaw 2 (b.drift ε) W)
    (he : EvolutionOn Q G μ W 2 ε L C T V v η J b D)
    (ho : Outcome Q G f₀ μ V v η J 2 γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (hr : r ≤ R-T) (hB : MeasurableSet[F r] B)
    (hh : 0 < h) (hh1 : h < 1) (hq : b.index < q) (hqα : q < 2) :
    let σ := first η T 2 v C
    let A₀ := stateExpectation P Q B univ h (X R) (V 0)
    let A₁ := stateExpectation P Q B (aliveEvent σ T) h (X (R-T)) (V T)
    let D' := ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ 2 v σ T ζ ∂Q
    let F' := ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R 2 b.index h s
    A₀+D' ≤ A₁+F'+Q (aliveEvent σ T)ᶜ ∧ A₁+F' ≤ A₀+D' := by
  intro σ A₀ A₁ D' F'
  have hD := actual_gaussian_dual_fixedLag hx ho hT hTR hh hh1 hq hqα hB
  have hF := actual_gaussian_forward_fixedLag (B:=B) hx ho hT hTR hh hq
  apply grid_limit_crossing_bound ho.stop hD hF
  intro n
  simpa only [← ho.raw.index] using gaussian_reflected_grid hx D hw he ho hTR.le hr hB
    (n+1) (mesh T n) (mesh_mono T n) (mesh_end T n) h hh

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_stable_fixed_compare
#print axioms G04.Dual.Grid.actual_gaussian_fixed_compare
