import L14Increment.MarkTime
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

@[instance_reducible] def info (a : Stable.Index) (Z : Ω → Full) (t : ℝ≥0) :=
  MeasurableSpace.comap (prior a t ∘ Z) inferInstance

omit m in
theorem observation (a : Stable.Index) (Z : Ω → Full) (t : ℝ≥0) :
    Measurable[info a Z t] (prior a t ∘ Z) := Measurable.of_comap_le le_rfl

omit m in
theorem first_more {s t : ℝ≥0} (hs : s ≤ t) {C : Ω → Counts}
    {J : MeasurableSpace Ω} (h : Measurable[J] (firstCounts a t ∘ C)) :
    Measurable[J] (firstCounts a s ∘ C) := by
  apply @Measurable.of_eval Ω (Early a s) (fun _ => ℕ) J _
  intro j
  exact (measurable_pi_apply (⟨j.val,fun z hz => (j.property z hz).trans hs⟩ : Early a t)).comp h

variable {Z : Ω → Full} {Y : Ω → Tight.State}

def history (a : Stable.Index) (hz : Measurable Z) : Filtration ℝ≥0 m where
  seq := info a Z
  mono' s t h := by
    have e := observation a Z t
    apply Measurable.comap_le
    exact ((Measurable.of_comap_le ((now_mono (Prod.fst ∘ Prod.fst ∘ Z) h).trans e.fst.fst.comap_le)).prodMk
      (Measurable.of_comap_le ((now_mono (Prod.snd ∘ Prod.fst ∘ Z) h).trans e.fst.snd.comap_le))).prodMk
      ((first_more (C:=Prod.fst ∘ Prod.snd ∘ Z) h e.snd.fst).prodMk
        (first_more (C:=Prod.snd ∘ Prod.snd ∘ Z) h e.snd.snd))
  le' t := ((prior_cont a t).measurable.comp hz).comap_le

theorem future [P.IsComplete] (hz : Measurable Z) (hy : Measurable Y)
    (hi : ∀ t, Indep (info a Z t) (later Y t) P) (t : ℝ≥0) :
    Indep (usual P (history a hz) t) (aug P (futureGap Y t)) P := by
  let G := usual P (history a hz) t
  let : MeasurableSpace Ω := m
  have hl (u : Ioi t) : G ≤ aug P (info a Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone (fun u : Ioi t => later Y u) := fun _ _ h => later_anti Y h
  have hf (u : Ioi t) : Indep (later Y u) G P :=
    indep_of_indep_of_le (aug_indep (hi u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : later Y u ≤ m := ((after_cont u).measurable.comp hy).comap_le
  have he : Indep (futureGap Y t) G P :=
    indep_iSup_of_antitone hf hb ((usual P (history a hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

theorem realize [P.IsComplete] (hz : Measurable Z) (hy : Measurable Y)
    (sub : ∀ t, now Y t ≤ info a Z t)
    (hi : ∀ t, Indep (info a Z t) (later Y t) P) :
    RawRealization P (usual P (history a hz)) Y := by
  have h (t) : now Y t ≤ usual P (history a hz) t :=
    (sub t).trans (le_usual (P:=P) (history a hz) t)
  have hf : pastFilter hy.fst ≤ usual P (history a hz) :=
    fun t => (seen_now Y t).trans (h t)
  exact ⟨inferInstance,inferInstance,fun t => indep_of_indep_of_le (hi t) (sub t) le_rfl,
    hf,fun t => (now_kept hy t).mono (h t) le_rfl,
    fun j c hc => (raw_known (Z:=Y) j hc).mono (h _) le_rfl,future hz hy hi,
    display_pred hf,display_local hf,path_display hf⟩

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.first_more
#print axioms SHEUnified.L14Increment.Marked.history
#print axioms SHEUnified.L14Increment.Marked.realize
