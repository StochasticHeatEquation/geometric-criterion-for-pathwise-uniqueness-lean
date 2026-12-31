import MSGJoint
import DotL11OriginalIncrement

/- R14 supplies the localized increment on the very same physical pair.
   Both interfaces are checked. The downstream estimate only needs L01's
   original old-center assertion, with constants chosen before the grid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
open ManyLog (Data Windows Sampling MaxSmall)
open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30.FixedGrid (original_grid_limit)
open OrdinaryVisit (actual_short modified_at_visits short_balls)
universe w
variable {α γ L : ℝ}

/-- The complete finite-set error family, before selecting any trial. -/
theorem localized_increment_actual (ok : RootAux.Admissible α γ) :
    ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C → LocalizedIncrement.{w} α γ H C := by
  filter_upwards [eventually_ge_atTop (horizon 1 γ)] with H hH C _
  exact original_grid_limit.{w} (C₀:=C) ok hH

/-- L36 on the original pairs using L11's actual LocalInput. No lower
bound on a nonzero increment and no spectral condition are required. -/
theorem two_visits_actual_L53 (ok : RootAux.Admissible α γ) : TwoVisits.{w} α γ := by
  obtain ⟨K,hK,sh⟩ := actual_short.{w} ok
  filter_upwards [eventually_ge_atTop (horizon 1 γ)] with H hH
  have hh : 32 ≤ H := (le_max_left _ _).trans hH
  have hp := zero_lt_one.trans ok.lower
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right hp ok.sub)
  have hk : 0 ≤ powerIndex α γ := by
    unfold powerIndex
    exact div_nonneg (by linarith [ok.upper]) (by positivity)
  have ha : 0 ≤ ManyLog.exponentA α γ := by unfold ManyLog.exponentA; positivity
  exact VisitPair.two_visits hh ha (zero_le_one.trans hK) sh
    (fun C₂ _ => modified_at_visits ok hh C₂) (L11.original_local_input ok hH)

variable (d : Data α γ)

/-- Full many-samples conclusion from the original old-center bound only. -/
theorem many_samples_of_ancestors (hL : 0 < L) (old : OldCenterInput.{w} d L) :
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
  many_samples_old_center d hL old (two_visits_actual_L53 d.admissible)

/-- Choose the leading constant from L30 before asking for the old-center
bound. No downstream grid or event is used to choose it. -/
theorem shared_grid_of_ancestors :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{w} α γ L ∧
      (OldCenterInput.{w} d L → SharedGrid.{w} d L) := by
  obtain ⟨K,hK,sh⟩ := short_balls.{w} d.admissible
  exact ⟨K,hK,sh,fun old => shared_grid d (zero_lt_one.trans_le hK) sh old
    (localized_increment_actual d.admissible)⟩

end Unified.ManySamples
