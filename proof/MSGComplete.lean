import MSGNativeCenter

/- L53 for arbitrary physical carrier universes. No failure
   hypothesis, spectrum, additional grid or master sequence is used
   in the original assertion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open VisitPair
open ManyLog (Pair Windows Data Sampling MaxSmall Errors Small)
universe w
variable {α γ L : ℝ} (d : Data α γ)
set_option maxHeartbeats 1300000

/-- Any positive leading constant from the original terminal tests can
be used, with the rate hypothesis at the summation grid only. -/
theorem many_samples_at_constant (hL : 0 < L) :
    ∃ W : Windows, W.lap = L ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) :=
  many_samples_of_ancestors d hL (Native.old_center.{w} d hL)

/-- The original many-samples conclusion with the actual ordinary
short-Laplace constant chosen before the grid and the trials. -/
theorem many_samples :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{w} α γ L ∧
    ∃ W : Windows, W.lap = L ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  obtain ⟨K,hK,sh⟩ := OrdinaryVisit.short_balls.{w} d.admissible
  exact ⟨K,hK,sh,many_samples_at_constant d (zero_lt_one.trans_le hK)⟩

theorem shared_grid_actual (hL : 0 < L) (sh : ShortBalls.{w} α γ L) :
    SharedGrid.{w} d L :=
  shared_grid d hL sh (Native.old_center d hL) (localized_increment_actual d.admissible)

/-- Read an already selected p, for instance the B106 master sequence.
The caller can keep any other estimates on that very same p. -/
theorem at_selected {W : Windows} {e : Errors.{w} α γ W} {c : ℝ}
    (many : ManyLog.Many d W e c) (p : ℕ → Pair.{w} α γ) (K : ℕ → ℝ)
    (sp : Sampling d p K) (tail : MaxSmall p) (paid : ∀ i, Small p (e.both d i)) :
    SameEvent.upperValue d W p = W.values d p ∧
      (∀ i, Small p (e.upper d i)) ∧
      ∀ᶠ N : ℕ in atTop, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
          ((W.J d i:ℝ)*W.η d i)⁻¹ *
            ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  refine ⟨SameEvent.values d W p,fun i =>
    (paid i).restrict fun _ h => List.mem_append.mpr (.inr h),?_⟩
  filter_upwards [many] with N hN
  exact positive_loss (hN p K sp tail ((paid N).restrict fun _ h => List.mem_append.mpr (.inl h)))

end Unified.ManySamples
