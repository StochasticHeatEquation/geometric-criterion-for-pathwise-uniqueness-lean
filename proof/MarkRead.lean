import ClearAgreement

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

abbrev MarkTape (I : Finset ℤ) := I → Measure (ℝ≥0 × ℝ)

def stripCell (M : Model I) (i : I) : Set Stable.Point :=
  {p | p.2.1 ∈ Ico (Unified.Theory11.cell M i) (Unified.Theory11.cell M i + M.l)}

def siteMarks (M : Model I) (ν : Measure Stable.Point) : MarkTape I :=
  fun i => (ν.restrict (stripCell M i)).map (fun p => (p.1,p.2.2))

theorem siteMarks_meas (M : Model I) : Measurable (siteMarks M) := by
  apply Measurable.of_eval
  intro i
  apply Measure.measurable_of_measurable_coe
  intro U hU
  have hp : Measurable (fun p : Stable.Point => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hi : MeasurableSet (stripCell M i) := measurable_snd.fst measurableSet_Ico
  simp only [siteMarks,Measure.map_apply hp hU,Measure.restrict_apply (hp hU)]
  exact Measure.measurable_coe ((hp hU).inter hi)

def testMark (i : I) (u : ℝ≥0) (ε K : ℝ) (B : Unified.Theory11.Tests) :=
  (Ioc 0 u ×ˢ Ioc ε K) ∩ {p : ℝ≥0 × ℝ | ((p.1:ℝ),i.val,p.2) ∈ B.val}

theorem testMark_meas (i : I) (u : ℝ≥0) (ε K : ℝ) (B : Unified.Theory11.Tests) :
    MeasurableSet (testMark i u ε K B) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).inter
    ((show Measurable (fun p : ℝ≥0 × ℝ => ((p.1:ℝ),i.val,p.2)) by fun_prop)
      (TopologicalSpace.isOpen_of_mem_countableBasis B.property).measurableSet)

theorem same_test (M : Model I) (α : Stable.Index) (u : ℝ≥0) (K : ℝ) {ε : ℝ}
    (hp : 0 < ε) (B : Unified.Theory11.Tests) (i : I) (ν : Measure Stable.Point) :
    siteMarks M ν i (testMark i u ε K B) = ν (testBox M α u K hp B i).carrier := by
  have hm : Measurable (fun p : Stable.Point => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  rw [siteMarks,Measure.map_apply hm (testMark_meas ..),
    Measure.restrict_apply (hm (testMark_meas ..))]
  congr 1
  ext p
  simp only [testMark,stripCell,testBox,Unified.Theory11.box,mem_inter_iff,mem_prod,mem_preimage,
    mem_ofPred_eq]
  tauto

variable (L : Unified.Theory11.Scheme M α K T)

def tapeHits (u : ℝ≥0) (q : ℕ) (ν : MarkTape I) (B : Unified.Theory11.Tests) : ℕ := by
  classical
  exact if ∃ i : I, ν i (testMark i u (L.q.d q) K B) ≠ 0 then 1 else 0

theorem tapeHits_meas (u : ℝ≥0) (q : ℕ) : Measurable (tapeHits L u q) := by
  classical
  apply Measurable.of_eval
  intro B
  have he : MeasurableSet {ν : MarkTape I | ∃ i, ν i (testMark i u (L.q.d q) K B) ≠ 0} := by
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((Measure.measurable_coe (testMark_meas ..)).comp (measurable_pi_apply i))
      (measurableSet_singleton 0).compl
  exact Measurable.ite he measurable_const measurable_const

def tapeCap (a : State I) (u : ℝ≥0) (r : MarkTape I) :=
  evaluate L (min T u) (a,fun q => Unified.Theory11.decode I (tapeHits L (min T u) q r))

theorem tapeCap_meas (a : State I) (u : ℝ≥0) : Measurable (tapeCap L a u) :=
  (evaluate_measurable L (min T u)).comp (measurable_const.prodMk
    (Measurable.of_eval fun q => (decode_measurable I).comp (tapeHits_meas L (min T u) q)))

theorem tapeCap_eq (a : State I) (u : ℝ≥0) (ν : Measure Stable.Point) :
    tapeCap L a u (siteMarks M ν) = capMap L (a,ν) u := by
  have eq (q : ℕ) : tapeHits L (min T u) q (siteMarks M ν) = counts L (min T u) q ν := by
    funext B
    simp only [tapeHits,counts,same_test M α (min T u) K (L.q.pos q)]
  simp only [tapeCap,capMap,eq]

def tapePath (M : Model I) (α : Stable.Index) (a : State I) (r : MarkTape I)
    (u : ℝ≥0) : State I :=
  limUnder atTop (fun k => tapeCap (schemes M α ⌈u⌉₊ k) a u r)

theorem tapePath_meas (M : Model I) (α : Stable.Index) (a : State I) :
    Measurable (tapePath M α a) :=
  Measurable.of_eval fun u => (StronglyMeasurable.limUnder (l := atTop)
    (fun k => (tapeCap_meas (schemes M α ⌈u⌉₊ k) a u).stronglyMeasurable)).measurable

theorem tapePath_eq (M : Model I) (α : Stable.Index) (a : State I) (ν : Measure Stable.Point) :
    tapePath M α a (siteMarks M ν) = flowMap M α (a,ν) := by
  funext u
  simp only [tapePath,flowMap,tapeCap_eq]

theorem marked_representation {a : State I} (h : Forever M N (fun _ => 0) (fun _ => a) X) :
    ∃ f : MarkTape I → Unified.Theory11.Path I, Measurable f ∧
      ∀ᵐ ω ∂P, ∀ t, X ω t = f (siteMarks M (N.N ω)) t := by
  refine ⟨tapePath M α a,tapePath_meas M α a,?_⟩
  filter_upwards [read_zero M a N h] with ω hw t
  rw [tapePath_eq]
  exact hw t

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.siteMarks_meas
#print axioms Unified.Theory12.DC30.siteMarks_meas
#check Unified.Theory12.DC30.same_test
#print axioms Unified.Theory12.DC30.same_test
#check Unified.Theory12.DC30.tapeCap_eq
#print axioms Unified.Theory12.DC30.tapeCap_eq
#check Unified.Theory12.DC30.marked_representation
#print axioms Unified.Theory12.DC30.marked_representation
