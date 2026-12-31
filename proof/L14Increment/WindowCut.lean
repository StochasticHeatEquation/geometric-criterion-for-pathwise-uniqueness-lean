import L14Increment.Access
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Marked
open Unified.Couple
variable {Y : Ω → Source a} {C : Ω → Counts}

theorem from_cut (hy : MeasurePreserving Y P (sourceLaw a))
    (hc : C =ᵐ[P] counts (madeDriver a) ∘ Y)
    (S : Set Point) (J : JumpIndex → CutIndex)
    (hj : ∀ i, (box a (J i)).carrier = (jumpCell a i).carrier ∩ S)
    (hm : ∀ i, Measurable[H] (fun ω => C ω (J i)))
    (A : Window a) (ha : A.carrier ⊆ S) :
    Measurable[aug P H] ((madeDriver a).count A ∘ Y) := by
  let D := madeDriver a
  let M : Ω → Measure Point := fun ω => (D.N (Y ω)).restrict S
  have hd : Restricted.Access a P H M := by
    constructor
    · intro n
      filter_upwards [hy.quasiMeasurePreserving.ae
        (D.version (jumpCell a (n,n,n,n)))] with ω hw
      rw [Restricted.full_box] at hw
      apply ne_top_of_le_ne_top _ (Measure.restrict_le_self (μ:=D.N (Y ω)) (s:=S)
        (JumpBoxes.box n))
      rw [hw]
      exact ENNReal.natCast_ne_top _
    · filter_upwards [hy.quasiMeasurePreserving.ae (JumpBoxes.cover D)] with ω hw
      exact ae_restrict_of_ae hw
    · intro i
      have he := (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hm i)
      apply Restricted.congr_ae (he.mono (le_aug P H) le_rfl)
      filter_upwards [hc,hy.quasiMeasurePreserving.ae (D.version (box a (J i)))] with ω h k
      change (C ω (J i) : ℝ≥0∞) = (D.N (Y ω)).restrict S (jumpCell a i).carrier
      rw [Measure.restrict_apply (jumpCell a i).measurable,← hj,h]
      exact k.symm
  have emb : MeasurableEmbedding (fun n : ℕ => (n:ℝ≥0∞)) :=
    (measurable_of_countable _).measurableEmbedding Nat.cast_injective
  apply emb.measurable_comp_iff.mp
  apply Restricted.congr_ae (Restricted.meas_eval hd A.measurable)
  filter_upwards [hy.quasiMeasurePreserving.ae (D.version A)] with ω he
  change (D.N (Y ω)).restrict S A.carrier = _
  rw [Measure.restrict_apply A.measurable,inter_eq_self_of_subset_left ha]
  exact he

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.from_cut
