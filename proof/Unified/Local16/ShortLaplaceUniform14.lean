import Unified.Local16.BiasedHitLowMassOrdinary14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

/-- Actual ordinary L30 relative short bound on the exact fixed finite grid
and bounded shifts gives precisely the remaining assumption of the fully
compiled original unified hit-oscillation sequence theorem. No relative
change of the prescribed o_n(m) errors and no reselection of a subsequence. -/
theorem fixed_short_grid_uniform_from_ordinary {α γ : ℝ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous]
    {Ln : ∀ n, ClockRoot.Driver (Pn n) (Fn n) α}
    {Bn : ℕ → Local16.Strong.Fixed α}
    (hg : RootAux.Admissible α γ)
    (K : ℕ → ℝ≥0 → Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (Ln n) (Bn n) γ (K n))
    (g : PaperGrid) (R C : ℝ) (err : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 →
      ∀ x : ℝ, |x| ≤ 2 → let gp : PaperGrid := {g with t:=t}
      ∀ i : Fin (gp.J (massPower α γ)),
      Unified.Hit27.ShortError (K n (gp.T-gp.v (massPower α γ) i))
        (Unified.Hit27.test x R gp.q gp.bStar)
        ((gp.T-gp.v (massPower α γ) i:ℝ≥0):ℝ) (massPower α γ) C (err n)) :
    ∀ᶠ n in atTop, ∀ t : ℝ≥0, 5/4 ≤ t → t ≤ 3/2 →
      ∀ x : ℝ, |x| ≤ 2 → FixedShortGrid (Ln n) (Bn n) γ {g with t:=t} x R C (err n) := by
  filter_upwards [h] with n hn
  intro t ht ht' x hx
  exact fixed_short_grid_from_ordinary hg (K n) (hK n) {g with t:=t} x R C (err n) (hn t ht ht' x hx)

#print axioms fixed_short_grid_uniform_from_ordinary
end SHEG14.FirstHit
