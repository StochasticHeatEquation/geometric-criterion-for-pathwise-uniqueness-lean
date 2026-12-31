import Actual.Construction
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Limit.Layer α k)

structure Observation {α : Index} {k : ℕ} (L : Limit.Layer α k) where
  carrier : Set Point
  measurable : MeasurableSet carrier
  finite : Limit.select L (intensity α) carrier ≠ ∞

def pullback (A : Observation L) : Window α :=
  Limit.pullWindow L A.carrier A.measurable A.finite

def count (A : Observation L) := D.count (pullback L A)

theorem projected_eval {s : Set Point} (hs : MeasurableSet s) :
    Measurable (fun ω => observed D L ω s) := by
  simp only [observed,Limit.select,Measure.map_apply (Limit.relabel_meas L) hs,
    Measure.restrict_apply (Limit.relabel_meas L hs)]
  exact D.eval _ ((Limit.relabel_meas L hs).inter (Limit.markSet_meas L))

theorem projected_count (A : Observation L) :
    (∀ᵐ ω ∂P, observed D L ω A.carrier = (count D L A ω : ℝ≥0∞)) ∧
      P.map (count D L A) = poissonMeasure (Limit.select L (intensity α) A.carrier).toNNReal :=
  Limit.counts D L _ A.measurable A.finite

theorem projected_disjoint (n : ℕ) (A : Fin n → Observation L)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => count D L (A i)) P := by
  apply D.disjoint n (fun i => pullback L (A i))
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (hd hij) hi.1 hj.1

theorem projected_past (t : ℝ≥0) (A : Observation L)
    (ht : ∀ z ∈ A.carrier, z.1 ≤ t) : Measurable[F t] (count D L A) :=
  D.past t (pullback L A) fun z hz => ht (Limit.relabel L z) hz.1

theorem projected_future (t : ℝ≥0) :
    Indep (F t) (⨆ A : {B : Observation L // ∀ z ∈ B.carrier, t < z.1},
      MeasurableSpace.comap (count D L A.val) inferInstance) P := by
  refine indep_of_indep_of_le (D.future t) le_rfl (iSup_le fun A => ?_)
  exact le_iSup (fun B : {U : Window α // ∀ z ∈ U.carrier, t < z.1} =>
    MeasurableSpace.comap (D.count B.val) inferInstance)
      ⟨pullback L A.val,fun z hz => A.property (Limit.relabel L z) hz.1⟩

/-- Only the observed past is needed, e.g. under its usual augmentation.
The auxiliary marks used to construct the Gaussian approximation can be
forgotten. No subfiltration is substituted on the limiting space. -/
theorem stage_observable (G : Filtration ℝ≥0 m) [G.IsComplete P]
    (hG : ∀ t (A : Observation L), (∀ z ∈ A.carrier, z.1 ≤ t) →
      Measurable[G t] (fun ω => observed D L ω A.carrier))
    {a γ : ℝ} (μ : FiniteMeasure ℝ) (b : Conditional.Scheme a) (hk : 0 < k)
    (hg : γ ∈ Icc (0:ℝ) 1) :
    Paths.PredictableField G.predictable (stage D L μ b hk hg) := by
  have hh := history_pred_of_known D L G (by
    intro t s hs A hA
    let U : Observation L := ⟨s ∩ region k t,hs.inter (region_meas k t),
      ne_top_of_le_ne_top ((Limit.boxes D L).2.2.1 t) (measure_mono inter_subset_right)⟩
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P)
      ((hG t U (fun _ hz => hz.2.1.2)) hA)
    filter_upwards [(Limit.boxes D L).1] with ω hw
    simp only [mem_preimage,observed,clean_eq hw]
    exact Iff.rfl)
  let : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
  let g := fun z : (ℝ≥0 × Ω) × ℝ => (history k (observed D L z.1.2) z.1.1,(z.1.1:ℝ),z.2)
  have hm : Measurable g :=
    ((hh.comp measurable_fst).prodMk
      ((NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=G)).comp
        measurable_fst)).prodMk measurable_snd))
  exact measurable_real_toNNReal.comp
    ((field_meas (recipe L b hk hg) μ (1/(k:ℝ))).comp (f:=g) hm)

end SHEClosed.Actual.Driven
