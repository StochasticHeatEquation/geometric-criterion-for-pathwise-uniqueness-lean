import MSGVisitShort
import Unified.Laplace30.VisitActual

/- L51 supplies the modified first increment on ordinary paths and the
   actual order for the short test. Each invocation uses the two original
   paths, with the lower path first in L51's notation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.OrdinaryVisit
open Local16
open Laplace30 Laplace30.Coarse
open VisitPair (Trial Near ShortInput ModifiedInput FirstWindow SecondWindow)
open Laplace30.Coarse.FirstVisit (LaplaceOrder)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w
variable {α γ H : ℝ}
set_option maxHeartbeats 1100000

theorem modified_at_visits (ok : RootAux.Admissible α γ) (hH : 32 ≤ H)
    (C₂ : ℝ) : ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E := by
  obtain ⟨c,hc,h⟩ := FirstVisit.modified_first_visit_paths.{w}
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ hH C₂
  refine ⟨c,1,hc,zero_lt_one,1,1,zero_lt_one,zero_lt_one,?_⟩
  intro t _ hμ _ ε he
  have h₀ : obs (heatKernel (2*H+4)) t.μ ≤ C₂ := (heat_zero _ _).le.trans hμ
  have step := h (ofFixed t.b) t.μ t.ν h₀ t.supp t.size ε he
    t.Ω t.Ω t.ms t.ms t.P t.P t.prob t.prob t.F t.F
    t.complete t.right t.complete t.right t.d t.d t.Y t.X t.v' t.v t.y t.x
  rw [←first_obs (show 0 < H by linarith) ε]
  exact step

theorem actual_short (ok : RootAux.Admissible α γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ShortInput.{w} α γ (ManyLog.exponentA α γ) K :=
  short_at_visits ok (FirstVisit.actual_laplace_order ok)

end Unified.ManySamples.OrdinaryVisit

namespace Unified.ManySamples
open VisitPair
open ManyLog (Data Windows Sampling MaxSmall)
open OrdinaryVisit
open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
universe w
variable {α γ L : ℝ} (d : Data α γ)

include d in
/-- Only the localized increment of the original pair is still supplied
externally in this application of L36. -/
theorem two_visits_of_localized
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B) :
    TwoVisits.{w} α γ := by
  obtain ⟨K,hK,sh⟩ := actual_short.{w} d.admissible
  refine two_visits_of_estimates d (zero_le_one.trans hK) sh ?_ localInc
  filter_upwards [eventually_ge_atTop (32:ℝ)] with H hH C₂ _
  exact modified_at_visits d.admissible hH C₂

/-- Composition of the physical L30, L51, L36 and L50 estimates.
The explicit original inputs are the old-center bound and the localized
Laplace increment. The error hypotheses remain inside each fixed N. -/
theorem many_samples_of_old_and_localized (hL : 0 < L)
    (old : OldCenterInput.{w} d L)
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B) :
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
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) :=
  many_samples_old_center d hL old (two_visits_of_localized d localInc)

end Unified.ManySamples
