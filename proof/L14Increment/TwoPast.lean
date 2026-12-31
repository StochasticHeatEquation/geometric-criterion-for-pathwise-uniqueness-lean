import L14Increment.JointSubseq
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


abbrev Records := Tight.State × Tight.State
namespace Records

def together (t : ℝ≥0) (z : Records) := (before t z.1,before t z.2)

theorem continuous (t : ℝ≥0) : Continuous (together t) :=
  ((before_cont t).comp continuous_fst).prodMk ((before_cont t).comp continuous_snd)

@[instance_reducible] def info (Z : Ω → Records) (t : ℝ≥0) :=
  now (Prod.fst ∘ Z) t ⊔ now (Prod.snd ∘ Z) t

omit m in
theorem info_le (Z : Ω → Records) (t : ℝ≥0) :
    info Z t ≤ MeasurableSpace.comap (together t ∘ Z) inferInstance := by
  have hm : Measurable[MeasurableSpace.comap (together t ∘ Z) inferInstance]
      (together t ∘ Z) := Measurable.of_comap_le le_rfl
  exact sup_le hm.fst.comap_le hm.snd.comap_le

variable {Z : Ω → Records} {Y : Ω → Tight.State}

def history (hz : Measurable Z) : Filtration ℝ≥0 m where
  seq := info Z
  mono' _ _ h := sup_le_sup (now_mono _ h) (now_mono _ h)
  le' t := (info_le Z t).trans (((continuous t).measurable.comp hz).comap_le)

theorem future [P.IsComplete] (hz : Measurable Z) (hy : Measurable Y)
    (hi : ∀ t, Indep (info Z t) (later Y t) P) (t : ℝ≥0) :
    Indep (usual P (history hz) t) (aug P (futureGap Y t)) P := by
  let G := usual P (history hz) t
  let : MeasurableSpace Ω := m
  have hl (u : Ioi t) : G ≤ aug P (info Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone (fun u : Ioi t => later Y u) := fun _ _ h => later_anti Y h
  have hf (u : Ioi t) : Indep (later Y u) G P :=
    indep_of_indep_of_le (aug_indep (hi u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : later Y u ≤ m := ((after_cont u).measurable.comp hy).comap_le
  have he : Indep (futureGap Y t) G P :=
    indep_iSup_of_antitone hf hb ((usual P (history hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

theorem realize [P.IsComplete] (hz : Measurable Z) (hy : Measurable Y)
    (sub : ∀ t, now Y t ≤ info Z t)
    (hi : ∀ t, Indep (info Z t) (later Y t) P) :
    RawRealization P (usual P (history hz)) Y := by
  have h (t) : now Y t ≤ usual P (history hz) t :=
    (sub t).trans (le_usual (P:=P) (history hz) t)
  have hf : pastFilter hy.fst ≤ usual P (history hz) :=
    fun t => (seen_now Y t).trans (h t)
  exact ⟨inferInstance,inferInstance,fun t => indep_of_indep_of_le (hi t) (sub t) le_rfl,
    hf,fun t => (now_kept hy t).mono (h t) le_rfl,
    fun j c hc => (raw_known (Z:=Y) j hc).mono (h _) le_rfl,future hz hy hi,
    display_pred hf,display_local hf,path_display hf⟩

end Records

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Records.info_le
#print axioms SHEUnified.L14Increment.Records.future
#print axioms SHEUnified.L14Increment.Records.realize
