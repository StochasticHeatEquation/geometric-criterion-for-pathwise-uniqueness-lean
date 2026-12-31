import Unified.Local20.CapMarks
import Unified.Local20.WindowVariation

/-! A stopping-time measure emits a predictable heat profile strictly
after the insertion. No atom in the PRM can be discarded by treating
its random time as deterministic. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open TopologicalSpace ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} {η : Ω → FiniteMeasure ℝ}

/-- The stopped sigma field is available strictly after the stop. -/
theorem after_event (hτ : IsStoppingTime F τ) {A : Set Ω}
    (ha : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[F.predictable]
      {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
  let q := denseSeq ℝ≥0
  let E := fun n => Ioi (q n) ×ˢ (A ∩ {ω | τ ω ≤ (q n : WithTop ℝ≥0)})
  have he : {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} = ⋃ n, E n := by
    ext ⟨s,ω⟩
    simp only [mem_ofPred_eq,mem_iUnion,E,mem_prod,mem_Ioi,mem_inter_iff]
    constructor
    · rintro ⟨h,hw⟩
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (h.trans (WithTop.coe_lt_top s)).ne
      rw [← hr] at h
      have hd : Dense (range q) := denseRange_denseSeq _
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between (WithTop.coe_lt_coe.mp h)
      exact ⟨i,hj,hw,hr ▸ WithTop.coe_le_coe.mpr hi.le⟩
    · rintro ⟨i,hi,ha',ht⟩
      exact ⟨ht.trans_lt (WithTop.coe_lt_coe.mpr hi),ha'⟩
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_predictable_Ioi_prod (((hτ.measurableSet A).mp ha).2 (q i))

theorem after_read (hτ : IsStoppingTime F τ) {E : Type*} [MeasurableSpace E]
    {x : Ω → E} (hx : Measurable[hτ.measurableSpace] x) (e : E) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω =>
      if τ p.2 < (p.1 : WithTop ℝ≥0) then x p.2 else e) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  intro A ha
  have ht : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
    simpa using after_event hτ (A := univ) MeasurableSet.univ
  have h := after_event hτ (hx ha)
  by_cases he : e ∈ A
  · convert h.union ht.compl using 1
    ext p
    simp only [mem_preimage,mem_union,mem_ofPred_eq,mem_compl_iff]
    split <;> simp_all only [not_true_eq_false,true_and,false_and,or_false,or_true,not_false_eq_true]
  · convert h using 1
    ext p
    simp only [mem_preimage,mem_ofPred_eq]
    split <;> simp_all only [true_and,false_and]

theorem evolve_meas {S : Type*} [MeasurableSpace S] {a x : S → ℝ} {ν : S → FiniteMeasure ℝ}
    (hm : Measurable ν) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun w => HeatStart.evolve (ν w) (a w) (x w)) := by
  let hK : ∀ n, IsFiniteKernel (Window.clipKernel hm n) := Window.clipFinite hm
  have hh : Measurable (fun p : S × ℝ => heatKernel (a p.1) (x p.1-p.2)) :=
    measurable_heat.comp ((ha.comp measurable_fst).prodMk ((hx.comp measurable_fst).sub measurable_snd))
  apply measurable_of_tendsto_metrizable (fun n =>
    (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := Window.clipKernel hm n)).measurable)
  apply tendsto_pi_nhds.mpr
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [Window.clipEventually hm z] with n hn
  simp only [hn,HeatStart.evolve]

def earlier (τ : Ω → WithTop ℝ≥0) (η : Ω → FiniteMeasure ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) := prior (τ ω) (η ω) (s,y)

theorem earlier_pred (hτ : IsStoppingTime F τ) (hη : Measurable[hτ.measurableSpace] η) :
    PredictableField F (earlier τ η) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
    simpa using after_event hτ (A := univ) MeasurableSet.univ
  have hs : Measurable (fun p : ℝ≥0 × Ω => (p.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  have hr := after_read hτ hτ.measurable.untopA (0:ℝ≥0)
  have hm := after_read hτ hη 0
  have hd := hs.sub (NNReal.continuous_coe.measurable.comp hr)
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      if τ p.1.2 < (p.1.1 : WithTop ℝ≥0) then
        HeatStart.evolve (if τ p.1.2 < (p.1.1 : WithTop ℝ≥0) then η p.1.2 else 0)
          ((p.1.1:ℝ) - (if τ p.1.2 < (p.1.1 : WithTop ℝ≥0) then (τ p.1.2).untopA else 0 : ℝ≥0)) p.2
      else 0) := Measurable.ite (measurable_fst (β := ℝ) ht)
        (evolve_meas (hm.comp measurable_fst) (hd.comp measurable_fst) measurable_snd)
        measurable_const
  change Measurable (fun p : (ℝ≥0 × Ω) × ℝ => earlier τ η p.1.1 p.1.2 p.2)
  convert h using 1
  funext p
  simp only [earlier,prior,Real.toNNReal_coe]
  split_ifs <;> rfl

end Unified.Local20.Cap
