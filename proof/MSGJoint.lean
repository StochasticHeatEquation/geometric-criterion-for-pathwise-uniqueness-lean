import MSGL11
import MSGVisitBalls
import MSGUpper

/- A single choice of windows, event, error profiles and leading constant
   for downstream use. The fixed-grid hypotheses are still present. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open VisitPair
open ManyLog (Data Windows Sampling MaxSmall)
open DotTakeover.LocalizedAncestor.Many (OldCenterInput many_input)
universe w
variable {α γ L : ℝ} (d : Data α γ)

/-- Both presentations of the very same observations are available under
the chosen constants. The first form of the lower bound uses ManyLog's
joint list. The second uses only the two lists in the original lemma. -/
def SharedGrid (L : ℝ) : Prop :=
    ∃ W : Windows, W.lap = L ∧ W.c₀ = W.first/2 ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ e : ManyLog.Errors.{w} α γ W, ∃ c : ℝ, 0 < c ∧ ManyLog.Many d W e c ∧
      (∀ q : ℕ → ManyLog.Pair.{w} α γ, SameEvent.upperValue d W q = W.values d q) ∧
      ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l)

theorem shared_grid (hL : 0 < L) (short : ShortBalls.{w} α γ L)
    (old : OldCenterInput.{w} d L)
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      LocalizedIncrement.{w} α γ H C) :
    SharedGrid.{w} d L := by
  have vt : TwoVisits.{w} α γ := by
    apply two_visits_of_localized d
    filter_upwards [localInc] with H hl C hC
    exact localized_to_visits (hl C hC)
  obtain ⟨W,hW,half,hc₀,one,two,e,a,ha,anc,grid⟩ :=
    choose_windows d hL short (many_input old) vt
  refine ⟨W,hW,half,hc₀,one,two,e,W.second*W.first*a,
    mul_pos (mul_pos W.second_pos W.first_pos) ha,grid,SameEvent.values d W,?_⟩
  filter_upwards [grid_sum (W:=W) d one anc] with N hm
  refine ⟨hm.1,?_⟩
  intro p K hp tail terminal visits
  exact positive_loss (hm.2 p K hp tail terminal visits)

/-- Choose L from the actual ordinary short bound without using the
old-center or localized increment estimates to choose it. -/
theorem prepare_shared_grid :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{w} α γ L ∧
    (OldCenterInput.{w} d L →
      (∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C → LocalizedIncrement.{w} α γ H C) →
      SharedGrid.{w} d L) := by
  obtain ⟨L,hL,s⟩ := OrdinaryVisit.short_balls.{w} d.admissible
  exact ⟨L,hL,s,shared_grid d (zero_lt_one.trans_le hL) s⟩

end Unified.ManySamples
