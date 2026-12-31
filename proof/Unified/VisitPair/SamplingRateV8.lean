import Unified.VisitPair.SamplingSlabV8

/-! The uniform quantifiers for fixed sampling grids.  Offsets and active
sets are transformed before the ordinary pair is evaluated. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology

namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open ManyLog (unitTime)
universe w
variable {α γ u H C₂ c C e : ℝ}

/-- The ordinary first assertion, at one index and one fixed scale.
Every center and each ordered pair of starts use the very same error.
The ordinary pair has one driver for both equations. -/
def FirstAt (b : Strong.Fixed α) (γ u H C₂ c C e : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 2 → ∀ q : ManyLog.Ordinary.{w} α γ,
    q.coef.ξ = b.ξ / u^(powerIndex α γ) →
    q.coef.A = G23.Sampling.zoom u x b.A →
    heat (2*H+4) 0 q.base ≤ C₂ → supported q.inc → total q.inc ≤ 1 →
      c * total q.inc - e ≤ firstObs q.P q.X q.Y H C c

/-- An error of order o(m) under the original, positive sampling mass.
This quantifier precedes the choices of ordinary starts and centers. -/
def FirstRate (p : ℕ → ManyLog.Pair.{w} α γ) (u H C₂ c C : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧
    Tendsto (fun n => ε n / (p n).m) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, FirstAt.{w} (p n).coef γ u H C₂ c C (ε n)

/-- The size-zero case on the actual driver. No asymptotic hypothesis
and no positivity of the local increment are needed for this equality. -/
theorem zero_observation (q : ManyLog.Ordinary.{w} α γ) (hz : total q.inc = 0)
    (H C c : ℝ) :
    firstObs q.P q.X q.Y H C c = 0 := by
  exact observations_vanish (identical_zero (b:=q.coef) q.upper q.lower hz) _ _ _

/-- Extend an ordinary estimate proved at positive mass to the full
range of the original assertion, with the identical error. -/
theorem of_positive {b : Strong.Fixed α} (he : 0 ≤ e)
    (positive : ∀ x : ℝ, |x| ≤ 2 → ∀ q : ManyLog.Ordinary.{w} α γ,
      q.coef.ξ = b.ξ / u^(powerIndex α γ) →
      q.coef.A = G23.Sampling.zoom u x b.A →
      heat (2*H+4) 0 q.base ≤ C₂ → supported q.inc → total q.inc ≤ 1 →
      0 < total q.inc → c * total q.inc - e ≤ firstObs q.P q.X q.Y H C c) :
    FirstAt.{w} b γ u H C₂ c C e := by
  intro x hx q hξ hA hμ hs hz
  rcases (show 0 ≤ total q.inc from measureReal_nonneg).eq_or_lt with h|h
  · rw [zero_observation q h.symm,← h,mul_zero,zero_sub]
    exact neg_nonpos.mpr he
  · exact positive x hx q hξ hA hμ hs hz h

/-- Positive part of the exact deficit. This also handles any finite
prefix before the ordinary estimate becomes valid. -/
def deficit (p : ManyLog.Pair.{w} α γ) (D H C₂ c₀ c' C₀ : ℝ) (i : ℕ) : ℝ :=
  max 0 (c' * ancestor p (ManyLog.h i) (unitTime D i) H C₂ -
    observed p (ManyLog.h i) (unitTime D i) H c₀ C₀)

theorem finite_grids {p : ℕ → ManyLog.Pair.{w} α γ} {D c₀ c' C₀ : ℝ}
    (I : Finset ℕ)
    (hd : ∀ i ∈ I, Tendsto (fun n => deficit (p n) D H C₂ c₀ c' C₀ i) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ i ∈ I, c' * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
        observed (p n) (ManyLog.h i) (unitTime D i) H c₀ C₀ := by
  let d := fun i n => deficit (p n) D H C₂ c₀ c' C₀ i
  have nn (i n) : 0 ≤ d i n := le_max_left _ _
  refine ⟨fun n => ∑ i ∈ I, d i n, fun n => Finset.sum_nonneg fun i _ => nn i n, ?_, ?_⟩
  · simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum I (fun i hi => hd i hi))
  · intro n i hi
    apply sub_le_comm.mp
    exact (le_max_right _ _).trans
      (Finset.single_le_sum (f:=fun j => d j n) (fun j _ => nn j n) hi)

end Unified.VisitPair.FirstSampling
