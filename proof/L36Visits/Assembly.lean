import L36Visits.Modified
import MSGOriginal

/- Standalone adapter for the exact L53 declaration on the same family
of visits. There are no Laplace or driver hypotheses in TwoVisits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16
universe w
variable {α γ : ℝ}

theorem two_visits_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    TwoVisits.{w} α γ := by
  filter_upwards [eventually_ge_atTop (DotIntegrals.Localized.horizon 1 γ)] with H hH
  exact VisitPair.visits_physical ⟨ha.1,ha.2,hg.1,hg.2⟩ hH

theorem visits_of_admissible (ok : RootAux.Admissible α γ) : TwoVisits.{w} α γ :=
  two_visits_actual ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩

/-- Typecheck the actual many-samples consumer. The separate localized
ancestor estimate is still required by that original downstream ID. -/
theorem many_samples_with_visits (ok : RootAux.Admissible α γ)
    (d : ManyLog.Data α γ) {L : ℝ} (hL : 0 < L) (anc : LocalizedAncestorSum.{w} d L) :
    ∃ W : ManyLog.Windows, W.lap = L ∧ 0 < W.c₀ ∧
      VisitPair.FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      VisitPair.SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, ManyLog.Sampling d p K → ManyLog.MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), ManyLog.Windows.bracket (p n) (W.S d (p n) i l) :=
  many_samples_original d hL anc (visits_of_admissible ok)

end Unified.ManySamples
