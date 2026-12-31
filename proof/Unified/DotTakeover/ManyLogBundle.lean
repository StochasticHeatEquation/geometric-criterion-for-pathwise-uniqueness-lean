import Unified.DotTakeover.ManyLogWindowsUpperPoly
import Unified.DotTakeover.ManyLogWindowsOccupation

/-! The two fully proved original upper estimates are now simultaneously
available on ONE specified selected physical sequence. This wrapper
retains all other properties of the same sequence and never reselects
a coefficient or changes the law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.ManyLogBundle
open Unified.ManyLog (Data Windows Pair Sampling Upper)
open Unified.DotTakeover.JointSampling (SelectedShortRate)
open Unified.DotTakeover.ManyLogProjection (manyOccPost manyOccFirst)
open Unified.DotTakeover.Occupation (tailConstant)
open Unified.DotTakeover.SampleUpper (admissible_massPower_ge_one)
open Unified.DotTakeover.EarlyWindow (sampleTimes)
universe u v

/-- The complete original arbitrary adapted first-hit occupation bound,
for the same ManyLog.Windows physical pair sequence, over its actual Q. -/
def OccupationBound {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : ℕ→Pair.{u} α γ) : Prop :=
    ∃ C : ℝ, 1≤C ∧
      ∀ (i : ℕ) (_hi : 2 ≤ i) (_hJ : 0 < w.J d i) (M : ℝ) (hM : 0 < M),
        ∃ ε : ℕ→ℝ, (∀ n, 0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ t∈sampleTimes, ∀ x : ℝ, |x|≤2 →
          ∀ H : ℕ→Set (p n).Ω,
            (∀ j, MeasurableSet[(p n).F ((w.time d i j t).toNNReal)] (H j)) →
            manyOccPost d w (p n) i t x H ≤
              (1+Real.exp (w.C₁+1)*C)*(1+Real.log (w.J d i))*manyOccFirst d w (p n) i t x H+
              Real.exp (w.C₁+1)*tailConstant (admissible_massPower_ge_one d.admissible) d.b_pos.le hM*(w.u i)^M+ε n

theorem same_pair_upper_occupation {α γ : ℝ}
    (d : Data α γ) (w : Windows) (p : ℕ→Pair.{u} α γ) {K : ℕ→ℝ}
    (sample : Sampling d p K) (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp) :
    Upper (w.values d p) ∧ OccupationBound d w p :=
  ⟨Unified.DotTakeover.ManyLogProjectionPoly.same_pair_sample_upper d w p sample short wp,
    Unified.DotTakeover.ManyLogProjection.selected_same_pair_occupation d w p sample short⟩

/-- Any actual selected physical counterfamily witness, carrying its
first/ancestor/profile conditions A, can be augmented without changing
the selected pair. This is the adapter for the shared first/short/
ancestor selection, not an independent approximation sequence. -/
theorem augment_selected_counterfamily {α γ : ℝ}
    (d : Data α γ) (w : Windows) {K : ℕ→ℝ} (A : (ℕ→Pair.{u} α γ)→Prop)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp)
    (selected : ∃ p : ℕ→Pair.{u} α γ,
      Sampling d p K ∧ A p ∧ SelectedShortRate d.admissible p w.D.toNNReal d.b w.R) :
    ∃ p : ℕ→Pair.{u} α γ, Sampling d p K ∧ A p ∧
      SelectedShortRate d.admissible p w.D.toNNReal d.b w.R ∧
      Upper (w.values d p) ∧ OccupationBound d w p := by
  obtain ⟨p,hp,hA,hs⟩ := selected
  exact ⟨p,hp,hA,hs,same_pair_upper_occupation d w p hp hs wp⟩

end Unified.DotTakeover.ManyLogBundle
#print axioms Unified.DotTakeover.ManyLogBundle.same_pair_upper_occupation
#print axioms Unified.DotTakeover.ManyLogBundle.augment_selected_counterfamily

