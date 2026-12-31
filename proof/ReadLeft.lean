import MarkedOccupy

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

open TopologicalSpace

def readLeft (M : Model I) (α : Stable.Index) (a : State I)
    (z : ℝ≥0 × Measure Stable.Point) : State I :=
  limUnder atTop fun n => flowMap M α (a,z.2) (earlier z.1 n)

theorem readLeft_meas (M : Model I) (α : Stable.Index) (a : State I) :
    Measurable (readLeft M α a) := by
  have hf : Measurable (fun ν => flowMap M α (a,ν)) :=
    (flowMap_measurable M α).comp (measurable_const.prodMk measurable_id)
  have hm (n : ℕ) :
      Measurable (fun z : ℝ≥0 × Measure Stable.Point => earlier z.1 n) ∧
      Measurable (fun z : ℝ≥0 × Measure Stable.Point => flowMap M α (a,z.2) (earlier z.1 n)) := by
    induction n with
    | zero =>
      exact ⟨measurable_const,(measurable_pi_apply 0).comp (hf.comp measurable_snd)⟩
    | succ n ih =>
      have h : MeasurableSet {z : ℝ≥0 × Measure Stable.Point |
          denseSeq ℝ≥0 n < z.1 ∧ earlier z.1 n ≤ denseSeq ℝ≥0 n} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le ih.1 measurable_const)
      simp only [earlier]
      refine ⟨Measurable.ite h measurable_const ih.1,?_⟩
      simp only [apply_ite]
      exact Measurable.ite h ((measurable_pi_apply _).comp (hf.comp measurable_snd)) ih.2
  exact (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (hm n).2.stronglyMeasurable)).measurable

theorem flow_before_insert (M : Model I) (α : Stable.Index) (a : State I)
    (ν : Measure Stable.Point) (p : Stable.Point) (t : ℝ≥0) (ht : t < p.1) :
    flowMap M α (a,ν + Measure.dirac p) t = flowMap M α (a,ν) t := by
  rw [← tapePath_eq,← tapePath_eq]
  apply tape_causal M α a (b := t) _ (Set.mem_Iic.mpr le_rfl)
  intro i
  ext B hB
  let U := B ∩ (Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ))
  have hv : MeasurableSet U := hB.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hm : Measurable (fun p : Stable.Point => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hD : MeasurableSet (stripCell M i) := measurable_snd.fst measurableSet_Ico
  have hp : p ∉ (fun p : Stable.Point => (p.1,p.2.2)) ⁻¹' U ∩ stripCell M i :=
    fun h => ht.not_ge h.1.2.1.2
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB]
  change siteMarks _ _ i U = siteMarks _ _ i U
  simp only [siteMarks,Measure.map_apply hm hv,Measure.restrict_apply (hm hv),add_apply,
    Measure.dirac_apply' _ ((hm hv).inter hD),indicator_of_notMem hp,add_zero]

theorem readLeft_insert (M : Model I) (α : Stable.Index) (a : State I)
    (ν : Measure Stable.Point) (p : Stable.Point) (t : ℝ≥0) (h0 : 0 < t) (ht : t ≤ p.1) :
    readLeft M α a (t,ν + Measure.dirac p) = readLeft M α a (t,ν) := by
  have he (n : ℕ) : earlier t n < t := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      simp only [earlier]
      split
      · next h => exact h.1
      · exact ih
  unfold readLeft
  congr 1
  funext n
  exact flow_before_insert M α a ν p _ ((he n).trans_le ht)

theorem readLeft_eq {a : State I} (h : Forever M N (fun _ => 0) (fun _ => a) X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → readLeft M α a (t,N.N ω) = pre (X ω) t := by
  filter_upwards [read_zero M a N h] with ω hw t ht
  apply Tendsto.limUnder_eq
  simp only [← hw]
  exact (((h t).paths ω).tendsto_nhdsLT_leftLim t).comp (earlier_lim ht)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.readLeft_meas
#print axioms Unified.Theory12.DC30.readLeft_meas
#check Unified.Theory12.DC30.flow_before_insert
#print axioms Unified.Theory12.DC30.flow_before_insert
#check Unified.Theory12.DC30.readLeft_insert
#print axioms Unified.Theory12.DC30.readLeft_insert
#check Unified.Theory12.DC30.readLeft_eq
#print axioms Unified.Theory12.DC30.readLeft_eq
