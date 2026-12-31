import MSGSelect

/- An application to the actual counterfamilies of the log-gain argument.
   This is a second conclusion. The original many-samples statement itself
   is available without any counterexample or diagonal hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open ManyLog (Data Windows Errors Sampling MaxSmall Small band)
open G23.Sampling (Profile rate)
universe w
variable {α γ : ℝ}
set_option maxHeartbeats 1500000

open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
open ManyLog (LogGain cap)
variable (d : Data α γ) {L : ℝ}

/-- One choice of the windows, constants and large-grid cutoff before all
additional lists. The lower and upper readings refer to the exact same
selected physical pairs. -/
def PhysicalGrid (L : ℝ) : Prop :=
  ∃ W : Windows, W.lap = L ∧ W.c₀ = W.first/2 ∧ 0 < W.c₀ ∧
    FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
    SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
    ∃ e : Errors.{w} α γ W, ∃ c : ℝ, 0 < c ∧ ManyLog.Many d W e c ∧
    ∃ N₀ : ℕ, (∀ N ≥ N₀, ∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
      ∀ extra : ℕ → List Profile.{w+1}, ¬ LogGain.{w} α γ d.C d.G →
      ∃ p : ℕ → ManyLog.Pair.{w} α γ, Selected d W e extra p ∧
        SameEvent.upperValue d W p = W.values d p ∧
        ∀ N ≥ N₀, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
            ((W.J d i:ℝ)*W.η d i)⁻¹ *
              ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l)

theorem physical_grid (g : SharedGrid.{w} d L) : PhysicalGrid.{w} d L := by
  obtain ⟨W,hW,half,hc₀,one,two,e,c,hc,many,same,grids⟩ := g
  obtain ⟨N₀,start⟩ := eventually_atTop.1 (grids.and many)
  refine ⟨W,hW,half,hc₀,one,two,e,c,hc,many,N₀,fun N hN => (start N hN).1.1,?_⟩
  intro extra fail
  obtain ⟨p,sel⟩ := select_fixed_window d W e one extra fail
  refine ⟨p,sel,same p,?_⟩
  intro N hN
  exact positive_loss ((start N hN).2 p cap sel.sampling sel.tail (sel.many N))

/-- This accepts L37's exact leading constant and its ordinary short-ball
bound. There is no change of leading constant. -/
theorem selected_at_constant (hL : 0 < L) (short : ShortBalls.{w} α γ L)
    (old : OldCenterInput.{w} d L) : PhysicalGrid.{w} d L :=
  physical_grid d (shared_grid d hL short old (localized_increment_actual d.admissible))

/-- Alternatively choose the constant from the actual bound before
supplying L01's old-center result. -/
theorem selected_of_ancestors :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{w} α γ L ∧
      (OldCenterInput.{w} d L → PhysicalGrid.{w} d L) := by
  obtain ⟨K,hK,sh,make⟩ := shared_grid_of_ancestors.{w} d
  exact ⟨K,hK,sh,fun old => physical_grid d (make old)⟩

end Unified.ManySamples
