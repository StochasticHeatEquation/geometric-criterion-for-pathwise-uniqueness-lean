import Actual.ComparisonIff
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Law
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven Tight ProbabilityTheory
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : MarkedPRM δ P F) (B : MarkedPRM δ Q G)
    {ι : Type} [Fintype ι] [DecidableEq ι]

def atomWindow (A : ι → Window δ) (s : ι → Bool) : Window δ where
  carrier := {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true}
  measurable := by
    have he : {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true} =
        (⋃ i, (A i).carrier) ∩ ⋂ i, (if s i then (A i).carrier else (A i).carrierᶜ) := by
      ext x
      simp only [mem_inter_iff,mem_iUnion,mem_iInter,mem_ofPred_eq]
      exact and_congr_right fun _ => forall_congr' fun i => by cases s i <;> simp
    rw [he]
    apply (MeasurableSet.iUnion fun i => (A i).measurable).inter
    apply MeasurableSet.iInter
    intro i
    split
    · exact (A i).measurable
    exact (A i).measurable.compl
  finite := ne_top_of_le_ne_top (b:=∑ i, intensity δ (A i).carrier)
    (ENNReal.sum_ne_top.mpr (fun i _ => (A i).finite))
    ((measure_mono (s:={x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true})
      (t:=⋃ i, (A i).carrier) fun _ h => mem_iUnion.mpr h.1).trans
      (measure_iUnion_fintype_le _ _))

omit [DecidableEq ι] in
theorem disjoint_atoms (A : ι → Window δ) : Pairwise (fun s t =>
    Disjoint (atomWindow A s).carrier (atomWindow A t).carrier) := by
  intro s t h
  refine disjoint_left.mpr fun x hx hy => h (funext fun i => ?_)
  simpa using (hx.2 i).symm.trans (hy.2 i)

def mergeCounts (x : (ι → Bool) → ℕ) (i : ι) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ s, if s i then (x s:ℝ) else 0)

theorem count_partition (A : ι → Window δ) :
    (fun ω i => D.N ω (A i).carrier) =ᵐ[P]
      mergeCounts ∘ (fun ω s => D.count (atomWindow A s) ω) := by
  classical
  filter_upwards [ae_all_iff.mpr (fun s => D.version (atomWindow A s)),
    ae_all_iff.mpr (fun i => D.version (A i))] with ω hw ha
  funext i
  have he : (D.N ω).real (A i).carrier =
      ∑ s : ι → Bool, if s i then (D.N ω).real (atomWindow A s).carrier else 0 := by
    refine split_size (D.N ω) _ (disjoint_atoms A) (fun s => (atomWindow A s).measurable)
      (fun s => by rw [hw s];simp) _ _ ?_
    intro x
    constructor
    · intro hx
      exact ⟨fun j => decide (x ∈ (A j).carrier),by simp [hx],⟨i,hx⟩,fun j => by simp⟩
    rintro ⟨s,hs,hx⟩
    exact (hx.2 i).mpr hs
  simp only [measureReal_def,hw,ENNReal.toReal_natCast] at he
  rw [Function.comp_apply,mergeCounts,← he,ENNReal.ofReal_toReal (by rw [ha i]; simp)]

theorem finite_windows (A : ι → Window δ) :
    P.map (fun ω i => D.N ω (A i).carrier) = Q.map (fun z i => B.N z (A i).carrier) := by
  have hm : Measurable (mergeCounts (ι:=ι)) := measurable_of_countable _
  rw [Measure.map_congr (count_partition D A),Measure.map_congr (count_partition B A),
    ← Measure.map_map hm (Measurable.of_eval fun s => D.measurable _),
    ← Measure.map_map hm (Measurable.of_eval fun s => B.measurable _),
    (counts_indep D _ (disjoint_atoms A)).map_fun_eq_pi_map (fun s => (D.measurable _).aemeasurable),
    (counts_indep B _ (disjoint_atoms A)).map_fun_eq_pi_map (fun s => (B.measurable _).aemeasurable)]
  simp only [D.law,B.law]

end SHEClosed.Actual.Law
