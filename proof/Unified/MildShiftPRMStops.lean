import Unified.MildShiftPRMJoint

/-! Strong Markov translation for countably valued, finite stopping times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    (D : MarkedPRM a P F)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable)

include hτ hc

theorem split_meas {β : Type*} [MeasurableSpace β] {Y : ℝ≥0 → Ω → β}
    (h : ∀ r, Measurable (Y r)) : Measurable (fun ω => Y (τ ω) ω) := by
  have := hc.to_subtype
  intro S hS
  have he : (fun ω => Y (τ ω) ω) ⁻¹' S = ⋃ r : range τ, {ω | τ ω = r.val} ∩ (Y r.val ⁻¹' S) := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨⟨_,mem_range_self _⟩,rfl,hw⟩
    rintro ⟨r,hr,hw⟩
    change Y (τ ω) ω ∈ S
    rw [show τ ω = _ from hr]
    exact hw
  rw [he]
  exact MeasurableSet.iUnion fun r => ((initial_measurable hτ).mono
    ((filtration hτ).le 0) le_rfl (measurableSet_singleton r.val)).inter (h _ hS)

theorem split_past {β : Type*} [MeasurableSpace β] {Y : ℝ≥0 → Ω → β}
    (s : ℝ≥0) (h : ∀ r, Measurable[F (r+s)] (Y r)) :
    Measurable[filtration hτ s] (fun ω => Y (τ ω) ω) := by
  have := hc.to_subtype
  intro S hS
  have he : (fun ω => Y (τ ω) ω) ⁻¹' S = ⋃ r : range τ, {ω | τ ω = r.val} ∩ (Y r.val ⁻¹' S) := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨⟨_,mem_range_self _⟩,rfl,hw⟩
    rintro ⟨r,hr,hw⟩
    change Y (τ ω) ω ∈ S
    rw [show τ ω = _ from hr]
    exact hw
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  have hr : MeasurableSet[F (r.val+s)] {ω | τ ω = r.val} := by
    apply F.mono (show r.val ≤ r.val + s from le_self_add)
    simpa only [WithTop.coe_eq_coe] using hτ.measurableSet_eq r.val
  have hm := hr.inter (h r.val hS)
  refine ((stopping hτ s).measurableSet _).mpr ⟨le_iSup (fun t => F t) (r.val+s) _ hm,?_⟩
  intro t
  by_cases ht : r.val+s ≤ t
  · exact (show MeasurableSet[F t] _ from F.mono ht _ hm).inter (stopping hτ s t)
  · suffices {ω | τ ω = r.val} ∩ Y r.val ⁻¹' S ∩
        {ω | ((τ ω + s : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} = ∅ by
      rw [this]; exact @MeasurableSet.empty Ω (F t)
    ext ω
    simp only [mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe,notMem_empty,iff_false]
    exact fun hx => ht (hx.1.1 ▸ hx.2)

omit [IsProbabilityMeasure P] in
theorem sum_slices {A : Set Ω} (hA : MeasurableSet A) :
    P A = ∑' r : range τ, P (A ∩ {ω | τ ω = r.val}) := by
  have := hc.to_subtype
  have he : A = ⋃ r : range τ, A ∩ {ω | τ ω = r.val} := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun hw => ⟨⟨_,mem_range_self _⟩,hw,rfl⟩,fun ⟨_,hw,_⟩ => hw⟩
  conv => lhs; rw [he]
  refine measure_iUnion ?_ fun r => hA.inter ((initial_measurable hτ).mono
    ((filtration hτ).le 0) le_rfl (measurableSet_singleton r.val))
  intro i j hij
  exact disjoint_left.mpr fun ω hi hj =>
    hij (Subtype.ext ((show τ ω = i.val from hi.2).symm.trans hj.2))

omit hc in
theorem slice_past {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[filtration hτ s] A) (r : ℝ≥0) :
    MeasurableSet[F (r+s)] (A ∩ {ω | τ ω = r}) := by
  have hm := (((stopping hτ s).measurableSet _).mp hA).2 (r+s)
  have hr : MeasurableSet[F (r+s)] {ω | τ ω = r} := by
    apply F.mono (show r ≤ r + s from le_self_add)
    simpa only [WithTop.coe_eq_coe] using hτ.measurableSet_eq r
  convert hm.inter hr using 1
  ext ω
  simp only [mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe]
  grind

omit hτ hc in
def stoppedCount (τ : Ω → ℝ≥0) (A : Window a) (ω : Ω) := D.count (window (τ ω) A) ω

theorem count_meas (A : Window a) : Measurable (stoppedCount D τ A) :=
  split_meas hτ hc (Y := fun r => D.count (window r A)) (fun _ => D.measurable _)

theorem factor {ι : Type*} (A : ι → Window a) {s : ℝ≥0}
    (h : ∀ r i, ∀ p ∈ (window r (A i)).carrier, r+s < p.1)
    {B : Set Ω} (hB : MeasurableSet[filtration hτ s] B) {S : Set (ι → ℕ)} (hS : MeasurableSet S) :
    P (B ∩ profile (stoppedCount D τ) A ⁻¹' S) =
      P B * P (profile D.count A ⁻¹' S) := by
  have hm := (filtration hτ).le s _ hB
  have hx : Measurable (profile (stoppedCount D τ) A) :=
    measurable_pi_iff.mpr fun _ => count_meas D hτ hc _
  rw [sum_slices hτ hc (MeasurableSet.inter hm (hx hS)),sum_slices hτ hc (A:=B) hm,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro r
  let Y := profile (prm D r.val).count A
  let Z := D.count
  have hy : Measurable[futureCounts D.count (r.val+s)] Y := by
    let : MeasurableSpace Ω := futureCounts D.count (r.val+s)
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun C : after a (r.val+s) =>
      MeasurableSpace.comap (Z C.val) inferInstance) ⟨_,h r.val i⟩
  have heq : B ∩ profile (stoppedCount D τ) A ⁻¹' S ∩ {ω | τ ω = r.val} =
      (B ∩ {ω | τ ω = r.val}) ∩ Y ⁻¹' S := by
    ext ω
    by_cases hr : τ ω = r.val
    · have he : profile (stoppedCount D τ) A ω = Y ω := by
        funext i
        change D.count (window (τ ω) (A i)) ω = _
        rw [hr]; rfl
      simp [hr,he]
    simp [hr]
  rw [heq, (Indep_iff _ _ _).mp (D.future _) _ _ (slice_past hτ hB r.val) (hy hS)]
  have he := congrArg (fun ν : Measure (ι → ℕ) => ν S) (count_joint (prm D r.val) D A)
  rw [Measure.map_apply (show Measurable Y from measurable_pi_iff.mpr fun _ => (prm D r.val).measurable _) hS,
    Measure.map_apply (show Measurable (profile D.count A) from measurable_pi_iff.mpr fun _ => D.measurable _) hS] at he
  exact congrArg (P (B ∩ {ω | τ ω = r.val}) * ·) he

theorem stopped_law {ι : Type*} (A : ι → Window a) {S : Set (ι → ℕ)} (hS : MeasurableSet S) :
    P (profile (stoppedCount D τ) A ⁻¹' S) = P (profile D.count A ⁻¹' S) := by
  have he := factor D hτ hc A (s:=0)
    (fun r i => by simpa using window_after r (A i)) (B:=univ) MeasurableSet.univ hS
  simpa only [univ_inter, measure_univ, one_mul] using he

theorem stopped_map (A : Window a) : P.map (stoppedCount D τ A) = P.map (D.count A) := by
  ext S hS
  rw [Measure.map_apply (count_meas D hτ hc A) hS,Measure.map_apply (D.measurable A) hS]
  exact stopped_law D hτ hc (fun _ : Unit => A) (measurable_pi_apply () hS)

theorem stopped_disjoint {n : ℕ} (A : Fin n → Window a)
    (hd : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => stoppedCount D τ (A i)) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (count_meas D hτ hc (A i)).aemeasurable)).mpr
  simp only [stopped_map D hτ hc]
  rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable)]
  ext S hS
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => count_meas D hτ hc (A i)) hS,
    Measure.map_apply (measurable_pi_iff.mpr fun i => D.measurable (A i)) hS]
  exact stopped_law D hτ hc A hS

theorem stopped_future (s : ℝ≥0) :
    Indep (filtration hτ s) (futureCounts (stoppedCount D τ) s) P := by
  rw [future_profile,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  rw [stopped_law D hτ hc _ hS]
  refine factor D hτ hc _ ?_ hB hS
  rintro r i _ ⟨p,hp,rfl⟩
  exact add_lt_add_right (i.property _ hp.1) _

/-- The realization uses exactly the original measure shifted from τ,
discarding time zero. The stopping time takes countably many finite values. -/
def stoppedPRM (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable) : MarkedPRM a P (filtration hτ) where
  N ω := shiftedMeasure D (τ ω) ω
  eval B hB := split_meas hτ hc (Y := fun r ω => shiftedMeasure D r ω B)
    (fun r => (prm D r).eval B hB)
  count := stoppedCount D τ
  measurable := count_meas D hτ hc
  version A := by
    have := hc.to_subtype
    filter_upwards [ae_all_iff.mpr fun r : range τ => (prm D r.val).version A] with ω hw
    exact hw ⟨_,mem_range_self ω⟩
  law A := (stopped_map D hτ hc A).trans (D.law A)
  disjoint _ A hd := stopped_disjoint D hτ hc A hd
  past s A h := split_past hτ hc (Y := fun r => D.count (window r A)) s
    (fun r => by
      have he := (prm D r).past s A h
      rw [const] at he
      exact he)
  future := stopped_future D hτ hc

/-- At the restart, even the full profile, including windows meeting the
origin, is independent of the information available at the stopping time. -/
theorem stopped_initial :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (profile (stoppedPRM D hτ hc).count id) inferInstance) P := by
  rw [← zero hτ,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  change P (B ∩ profile (stoppedCount D τ) id ⁻¹' S) =
    P B * P (profile (stoppedCount D τ) id ⁻¹' S)
  rw [stopped_law D hτ hc _ hS]
  exact factor D hτ hc id (s:=0) (fun r i => by simpa using window_after r i) hB hS

end Unified.Shift
#print axioms Unified.Shift.factor
#print axioms Unified.Shift.stopped_law
#print axioms Unified.Shift.stopped_future
#print axioms Unified.Shift.stoppedPRM
#print axioms Unified.Shift.stopped_initial
