import Unified.Theory10.Simple
import Unified.Theory10.Patch

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M)

def firstMark (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = t ∧ ω ∉ absent D (upperBand a s hu hb hm)}


/-- A decreasing sequence of finite windows whose limiting count is zero
eventually has exactly zero count, by the integer versions. -/
theorem eventually_void (C : ℕ → Window a) (hc : Antitone fun n => (C n).carrier) :
    ∀ᵐ ω ∂P, D.N ω (⋂ n, (C n).carrier) = 0 → ∀ᶠ n in atTop, ω ∈ absent D (C n) := by
  filter_upwards [ae_all_iff.mpr fun n => D.version (C n)] with ω hw
  intro h
  have ht := tendsto_measure_iInter_atTop (μ := D.N ω)
    (fun n => (C n).measurable.nullMeasurableSet) hc
    ⟨0,by rw [hw]; simp⟩
  rw [h] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))] with n hn
  change D.N ω (C n).carrier < 1 at hn
  change D.N ω (C n).carrier = 0
  rw [hw, Nat.cast_lt_one] at hn
  rw [hw,hn,Nat.cast_zero]

theorem before_first (s : ℝ≥0) :
    {ω | (s : WithTop ℝ≥0) < firstMark D hu hb hm ω} =ᵐ[P]
      absent D (upperBand a s hu hb hm) := by
  obtain ⟨u,ha,hs,ht⟩ := exists_seq_strictAnti_tendsto s
  let C := fun n => upperBand a (u n) hu hb hm
  have hanti : Antitone (fun n => (C n).carrier) := by
    intro n k h p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans (ha.antitone h)⟩,hp.2⟩
  have he : (⋂ n, (C n).carrier) = (upperBand a s hu hb hm).carrier := by
    ext p
    rw [mem_iInter]
    constructor
    · intro h
      exact ⟨⟨(h 0).1.1,ge_of_tendsto' ht fun n => (h n).1.2⟩,(h 0).2⟩
    exact fun h n => ⟨⟨h.1.1,h.1.2.trans (hs n).le⟩,h.2⟩
  filter_upwards [eventually_void D C hanti] with ω hw
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt h) (sInf_le (show (s : WithTop ℝ≥0) ∈
      {t | ∃ v : ℝ≥0, (v : WithTop ℝ≥0) = t ∧ ω ∉ absent D (upperBand a v hu hb hm)}
      from ⟨s,rfl,hn⟩))
  · intro h
    rw [he] at hw
    obtain ⟨n,hn⟩ := (hw h).exists
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (hs n)) (le_sInf ?_)
    rintro _ ⟨v,rfl,hv⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hlt
    apply hv
    exact measure_mono_null (show (upperBand a v hu hb hm).carrier ⊆ (C n).carrier from
      fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hlt.le⟩,hp.2⟩) hn

theorem first_stopping [F.IsComplete P] :
    IsStoppingTime F (firstMark D hu hb hm) := by
  intro s
  let B := upperBand a s hu hb hm
  have h : MeasurableSet[F s] {ω | D.count B ω = 0} :=
    D.past s B (fun _ hp => hp.1.2) (measurableSet_singleton 0)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) h.compl
  filter_upwards [before_first D hu hb hm s,D.version B] with ω he hv
  change ((firstMark D hu hb hm ω) ≤ (s : WithTop ℝ≥0)) ↔ ¬ D.count B ω = 0
  change ((s : WithTop ℝ≥0) < firstMark D hu hb hm ω) ↔ D.N ω B.carrier = 0 at he
  rw [← not_lt,he,hv]
  simp

theorem cap_exhaustion (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∈ absent D (upperBand a T hu hb (show 0 < (n : ℝ) + 1 by positivity)) := by
  let C := fun n : ℕ => upperBand a T hu hb (show 0 < (n : ℝ) + 1 by positivity)
  have ha : Antitone (fun n => (C n).carrier) := by
    intro n k h p hp
    exact ⟨hp.1,hp.2.1,lt_of_le_of_lt (show (n : ℝ)+1 ≤ (k : ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1) hp.2.2⟩
  have he : (⋂ n, (C n).carrier) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨n,hn⟩ := exists_nat_gt p.2.2
    have hx : (n : ℝ) + 1 < p.2.2 := (mem_iInter.mp hp n).2.2
    linarith
  filter_upwards [eventually_void D C ha] with ω hw
  exact hw (by rw [he,measure_empty])

end Unified.Theory10
#print axioms Unified.Theory10.first_stopping
#print axioms Unified.Theory10.cap_exhaustion
