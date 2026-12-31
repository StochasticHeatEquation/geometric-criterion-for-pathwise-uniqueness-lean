import L14Increment.RichPast
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

set_option synthInstance.maxSize 640
open Marked
namespace Marked

@[instance_reducible] def fresh (a : Stable.Index) (Y : Ω → Counts) (t : ℝ≥0) :=
  MeasurableSpace.comap (lastCounts a t ∘ Y) inferInstance

@[instance_reducible] def delayed (a : Stable.Index) (Y : Ω → Counts) (t : ℝ≥0) :=
  ⨆ u : Ioi t, fresh a Y u

omit m in
theorem fresh_anti (a : Stable.Index) (Y : Ω → Counts) : Antitone (fresh a Y) := by
  intro s t h
  have e : Measurable[fresh a Y s] (lastCounts a s ∘ Y) := Measurable.of_comap_le le_rfl
  apply Measurable.comap_le
  apply @Measurable.of_eval Ω (Late a t) (fun _ => ℕ) (fresh a Y s) _
  intro j
  exact (measurable_pi_apply (⟨j.val,fun z hz => h.trans_lt (j.property z hz)⟩ : Late a s)).comp e

variable {Z : Ω → Full} {Y : Ω → Counts}
theorem clean [P.IsComplete] (hz : Measurable Z) (hy : Measurable Y)
    (hi : ∀ t, Indep (info a Z t) (fresh a Y t) P) (t : ℝ≥0) :
    Indep (usual P (history a hz) t) (aug P (delayed a Y t)) P := by
  let G := usual P (history a hz) t
  let : MeasurableSpace Ω := m
  have hl (u : Ioi t) : G ≤ aug P (info a Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone (fun u : Ioi t => fresh a Y u) := fun _ _ h => fresh_anti a Y h
  have hf (u : Ioi t) : Indep (fresh a Y u) G P :=
    indep_of_indep_of_le (aug_indep (hi u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : fresh a Y u ≤ m := ((last_cont a u).measurable.comp hy).comap_le
  have he : Indep (delayed a Y t) G P :=
    indep_iSup_of_antitone hf hb ((usual P (history a hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

end Marked
namespace Rows
variable (R : Rows i hg ν δ) {φ : ℕ → ℕ} {Z : Ω → Full}

theorem rich_fresh [P.IsComplete] (hz : Measurable Z)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
    (t : ℝ≥0) :
    Indep (usual P (history (source i) hz) t)
      (aug P (delayed (source i) (Prod.fst ∘ Prod.snd ∘ Z) t)) P ∧
    Indep (usual P (history (source i) hz) t)
      (aug P (delayed (source i) (Prod.snd ∘ Prod.snd ∘ Z) t)) P := by
  constructor
  · apply clean hz hz.snd.fst _ t
    intro s
    exact pass_factor (prior_cont (source i) s)
      ((last_cont (source i) s).comp continuous_snd.fst) lim
      (fun n => (R.later_indep (φ n) s).1)
  · apply clean hz hz.snd.snd _ t
    intro s
    exact pass_factor (prior_cont (source i) s)
      ((last_cont (source i) s).comp continuous_snd.snd) lim
      (fun n => (R.later_indep (φ n) s).2)

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.fresh_anti
#print axioms SHEUnified.L14Increment.Marked.clean
#print axioms SHEUnified.L14Increment.Rows.rich_fresh
