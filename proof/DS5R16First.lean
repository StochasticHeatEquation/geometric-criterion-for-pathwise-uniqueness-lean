import DS5SpliceRow
import DS5Selector
import Unified.Theory11.Mecke

/-! Earlier arrivals are tested on a countable dense family of times.
    This is a measurable relation on arbitrary raw measures. -/
noncomputable section
open TopologicalSpace
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


def past (W : Window a) (n : ℕ) :=
  W.carrier ∩ {p : Point | p.1 ≤ denseSeq ℝ≥0 n}

def free (W : Window a) : Set (Point × Input) :=
  {z | ∀ n, denseSeq ℝ≥0 n < z.1.1 → z.2 (past W n) = 0}

theorem free_meas (W : Window a) : MeasurableSet (free W) := by
  have eq : free W = ⋂ n, ({z : Point × Input | denseSeq ℝ≥0 n < z.1.1}ᶜ ∪
      {z | z.2 (past W n) = 0}) := by
    ext z
    simp only [free,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,imp_iff_not_or]
  rw [eq]
  refine MeasurableSet.iInter fun n => MeasurableSet.union
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).compl ?_
  have hs : MeasurableSet (past W n) :=
    W.measurable.inter (measurableSet_le measurable_fst measurable_const)
  exact measurableSet_eq_fun ((Measure.measurable_coe hs).comp measurable_snd) measurable_const

theorem free_iff (h : Good ν W.carrier) (hp : p ∈ points ν W.carrier) :
    (p,ν) ∈ free W ↔ IsFirst ν W.carrier p := by
  constructor
  · intro he
    refine ⟨hp,?_⟩
    intro q hq
    by_contra! e
    obtain ⟨_,⟨n,rfl⟩,lo,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_between e
    exact hq.2 (measure_mono_null
      (show {q} ⊆ past W n from singleton_subset_iff.mpr ⟨hq.1,lo.le⟩) (he n hi))
  · intro first n lt
    by_contra hn
    obtain ⟨q,hq,atom⟩ := exists_atom h hn
    exact (first.2 q ⟨hq.1,atom⟩).not_gt (hq.2.trans_lt lt)

def addPoint (z : Point × Input) : Input := z.2 + Measure.dirac z.1
theorem addPoint_meas : Measurable addPoint :=
  measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)

theorem before_add (W : Window a) (z : Point × Input) :
    (z.1,addPoint z) ∈ free W ↔ z ∈ free W := by
  have eq (n : ℕ) (lt : denseSeq ℝ≥0 n < z.1.1) : addPoint z (past W n) = z.2 (past W n) := by
    have out : z.1 ∉ past W n := fun h => lt.not_ge h.2
    have ms : MeasurableSet (past W n) :=
      W.measurable.inter (measurableSet_le measurable_fst measurable_const)
    rw [addPoint,Measure.add_apply,Measure.dirac_apply' _ ms,indicator_of_notMem out,add_zero]
  exact ⟨fun h n lt => (eq n lt).symm.trans (h n lt),fun h n lt => (eq n lt).trans (h n lt)⟩

def events (W : Window a) : Set Input := {ν | ν W.carrier ≠ 0}
theorem events_meas (W : Window a) : MeasurableSet (events W) :=
  (Measure.measurable_coe W.measurable) (measurableSet_singleton 0).compl

theorem earliest_atom (W : Window a) (h : Good ν W.carrier) :
    ν.restrict W.carrier {p | (p,ν) ∈ free W} =
      (events W).indicator (fun _ => (1:ℝ≥0∞)) ν := by
  by_cases he : ν W.carrier = 0
  · rw [indicator_of_notMem (show ν ∉ events W from not_not.mpr he)]
    exact le_zero_iff.mp ((measure_mono (subset_univ _)).trans (by rw [Measure.restrict_apply_univ,he]))
  rw [indicator_of_mem (show ν ∈ events W from he)]
  let r := selector ν W.carrier
  have hr : IsFirst ν W.carrier r := selected h he
  have eq : {p | (p,ν) ∈ free W} =ᵐ[ν.restrict W.carrier] {r} := by
    filter_upwards [ae_restrict_mem W.measurable,ae_restrict_of_ae (supported h)] with p hp hit
    change (p,ν) ∈ free W ↔ p = r
    rw [free_iff h ⟨hp,hit⟩]
    exact ⟨fun first => unique h hr first,fun e => e.symm ▸ hr⟩
  rw [measure_congr eq,Measure.restrict_apply (measurableSet_singleton r),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hr.1.1)]
  exact (atom h hr.1.2).1

#print axioms free_meas
#print axioms earliest_atom
end DS5.Push
