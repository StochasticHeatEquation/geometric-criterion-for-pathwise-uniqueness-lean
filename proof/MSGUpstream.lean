import MSGOriginal
import Unified.DotTakeover.LocalizedAncestor.ManyAdapter

/- Composition of L50's proved translation of the old-center estimate with
   the two observations from L36. The short bound used at unit time can
   have a different leading constant from the terminal bounds at scale N. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open VisitPair
open ManyLog (Data Windows Sampling MaxSmall exponentA)
open DotTakeover.LocalizedAncestor.Many (OldCenterInput many_input)
universe w
variable {α γ L : ℝ} (d : Data α γ)

/-- Identical conclusion to many_samples_original. In particular the error
is nonnegative, tends to zero and bounds the deficit for every n. -/
abbrev GridConclusion (L : ℝ) : Prop :=
    ∃ W : Windows, W.lap = L ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l)

/-- L50 chooses all of its constants using only the old-center input.
The two visit windows are chosen before the grid and the sequence. -/
theorem many_samples_old_center (hL : 0 < L)
    (old : OldCenterInput.{w} d L) (two : TwoVisits.{w} α γ) :
    GridConclusion.{w} d L :=
  many_samples_original d hL (many_input old) two

include d in
/-- Each argument here is a restriction of one of L36's three preceding
estimates. The joint choice of the two observation constants is by L36. -/
theorem two_visits_of_estimates {K : ℝ} (hK : 0 ≤ K)
    (short : ShortInput.{w} α γ (exponentA α γ) K)
    (modified : ∀ᶠ H : ℝ in atTop, ∀ C₂ : ℝ, 0 < C₂ →
      ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E)
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B) :
    TwoVisits.{w} α γ := by
  filter_upwards [eventually_ge_atTop (32:ℝ),modified,localInc] with H hH hm hl
  exact VisitPair.two_visits hH d.a_pos.le hK short hm hl

theorem many_samples_of_estimates (hL : 0 < L)
    (old : OldCenterInput.{w} d L) {K : ℝ} (hK : 0 ≤ K)
    (short : ShortInput.{w} α γ (exponentA α γ) K)
    (modified : ∀ᶠ H : ℝ in atTop, ∀ C₂ : ℝ, 0 < C₂ →
      ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E)
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B) :
    GridConclusion.{w} d L :=
  many_samples_old_center d hL old (two_visits_of_estimates d hK short modified localInc)

end Unified.ManySamples
