import Unified.PoissonPredictable
import Unified.Gaussian
import Mathlib.Probability.Process.Stopping

/-! Time translation by a finite stopping time on the original filtered probability space. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

include hτ in
theorem stopping (s : ℝ≥0) :
    IsStoppingTime F (fun ω => ((τ ω + s : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases h : s ≤ t
  · have hx := F.mono tsub_le_self _ (hτ (t-s))
    simpa only [WithTop.coe_le_coe,le_tsub_iff_right h] using hx
  · have hx (ω) : ¬ τ ω + s ≤ t := fun he => h (le_add_self.trans he)
    simp only [WithTop.coe_le_coe,hx,ofPred_false]
    exact @MeasurableSet.empty Ω (F t)

def filtration : Filtration ℝ≥0 m where
  seq s := (stopping hτ s).measurableSpace
  mono' := fun s t h => (stopping hτ s).measurableSpace_mono (stopping hτ t)
    (fun _ => WithTop.coe_le_coe.mpr (add_le_add_right h _))
  le' s := (stopping hτ s).measurableSpace_le

theorem zero : filtration hτ 0 = hτ.measurableSpace := by
  change (stopping hτ 0).measurableSpace = _
  simp [IsStoppingTime.measurableSpace]

theorem const (F : Filtration ℝ≥0 m) (r s : ℝ≥0) :
    filtration (τ := fun _ => r) (isStoppingTime_const F r) s = F (r+s) :=
  IsStoppingTime.measurableSpace_const F _

theorem le_filtration (s : ℝ≥0) : F s ≤ filtration hτ s :=
  (stopping hτ s).le_measurableSpace_of_const_le fun _ => WithTop.coe_le_coe.mpr le_add_self

theorem filtration_le {b : ℝ≥0} (hb : ∀ ω, τ ω ≤ b) (s : ℝ≥0) :
    filtration hτ s ≤ F (b+s) :=
  (stopping hτ s).measurableSpace_le_of_le_const fun ω =>
    WithTop.coe_le_coe.mpr (add_le_add_left (hb ω) s)

instance complete [F.IsComplete P] : (filtration hτ).IsComplete P :=
  ⟨fun _ hs t => le_filtration hτ t _ (Filtration.IsComplete.measurableSet_of_null hs t)⟩

instance rightContinuous [F.IsRightContinuous] : (filtration hτ).IsRightContinuous := by
  constructor
  intro s
  rw [Filtration.rightCont_eq]
  intro A hA
  have ha (r : ℝ≥0) (hr : s < r) :=
    (stopping hτ r).measurableSet A |>.mp
      (MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp hA r) hr)
  refine ((stopping hτ s).measurableSet A).mpr ⟨(ha (s+1) (by simp)).1,fun t => ?_⟩
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun r =>
    MeasurableSpace.measurableSet_iInf.mpr fun hr => ?_
  have he := (ha (s+(r-t)) (lt_add_of_pos_right _ (tsub_pos_of_lt hr))).2 r
  have eq (ω) : τ ω + (s + (r-t)) ≤ r ↔ τ ω + s ≤ t := by
    rw [← add_assoc,← le_tsub_iff_right (show r-t ≤ r from tsub_le_self), tsub_tsub_cancel_of_le hr.le]
  simpa only [WithTop.coe_le_coe,eq] using he

theorem past {b : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[F b] A) (s : ℝ≥0) :
    MeasurableSet[filtration hτ s] {ω | b < τ ω + s ∧ ω ∈ A} := by
  refine ((stopping hτ s).measurableSet _).mpr ⟨?_,fun t => ?_⟩
  · have hm := (stopping hτ s).measurableSpace_le' _ ((stopping hτ s).measurableSet_gt' b)
    simp only [WithTop.coe_lt_coe] at hm
    exact hm.inter ((le_iSup (fun r => F r) b) _ hA)
  · by_cases h : b ≤ t
    · have hm := (stopping hτ s).measurableSet_gt b
      simp only [WithTop.coe_lt_coe] at hm
      exact (show MeasurableSet[F t] {ω | b < τ ω + s ∧ ω ∈ A} from
        F.mono h _ (hm.inter hA)).inter (stopping hτ s t)
    · have he : {ω | b < τ ω + s ∧ ω ∈ A} ∩ {ω | (↑(τ ω + s) : WithTop ℝ≥0) ≤ ↑t} = ∅ := by
        ext ω
        simp only [mem_inter_iff,mem_ofPred_eq,WithTop.coe_le_coe,notMem_empty,iff_false]
        exact fun hx => h (hx.1.1.le.trans hx.2)
      rw [he]
      exact @MeasurableSet.empty Ω (F t)

/-- Pullback on predictable σ-fields, including the initial slice. -/
theorem predictable :
    Measurable[(filtration hτ).predictable, F.predictable]
      (fun p : ℝ≥0 × Ω => (τ p.2 + p.1,p.2)) := by
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet[(filtration hτ).predictable]
      ((fun p : ℝ≥0 × Ω => (τ p.2 + p.1,p.2)) ⁻¹' ({0} ×ˢ A))
    have hs : MeasurableSet[filtration hτ 0] {ω | τ ω = 0} := by
      rw [zero hτ]
      simpa only [WithTop.coe_eq_coe] using hτ.measurableSet_eq' 0
    have he : (fun p : ℝ≥0 × Ω => (τ p.2 + p.1,p.2)) ⁻¹' ({0} ×ˢ A) =
        {0} ×ˢ ({ω | τ ω = 0} ∩ A) := by
      ext p
      simp [and_assoc,and_left_comm]
    rw [he]
    exact measurableSet_predictable_singleton_bot_prod (hs.inter (le_filtration hτ 0 _ hA))
  · intro b A hA
    change MeasurableSet[(filtration hτ).predictable]
      ((fun p : ℝ≥0 × Ω => (τ p.2 + p.1,p.2)) ⁻¹' (Ioi b ×ˢ A))
    let B := fun s => {ω | b < τ ω + s ∧ ω ∈ A}
    let q := denseSeq ℝ≥0
    have he : (fun p : ℝ≥0 × Ω => (τ p.2 + p.1,p.2)) ⁻¹' (Ioi b ×ˢ A) =
        {0} ×ˢ B 0 ∪ ⋃ n, Ioi (q n) ×ˢ B (q n) := by
      ext ⟨s,ω⟩
      simp only [mem_preimage,mem_prod,mem_Ioi,mem_union,mem_singleton_iff,mem_iUnion,B,mem_ofPred_eq]
      constructor
      · rintro ⟨h,hω⟩
        by_cases hs : s = 0
        · subst s
          exact .inl ⟨rfl,h,hω⟩
        have hp : b - τ ω < s := by
          rcases le_total (τ ω) b with hl|hl
          · exact (tsub_lt_iff_right hl).mpr (by rwa [add_comm])
          rw [tsub_eq_zero_of_le hl]
          exact lt_of_le_of_ne bot_le (Ne.symm hs)
        obtain ⟨_,⟨n,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between hp
        have hx := (tsub_le_iff_right.mp (le_refl (b - τ ω))).trans_lt
          (add_lt_add_left hl (τ ω))
        exact .inr ⟨n,hu,by rwa [add_comm],hω⟩
      · rintro (⟨rfl,h₁,h₂⟩|⟨n,hn,h₁,h₂⟩)
        · exact ⟨h₁,h₂⟩
        exact ⟨h₁.trans (add_lt_add_right hn _),h₂⟩
    rw [he]
    exact (measurableSet_predictable_singleton_bot_prod (past hτ hA 0)).union
      (MeasurableSet.iUnion fun n => measurableSet_predictable_Ioi_prod (past hτ hA (q n)))

theorem field {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField (filtration hτ).predictable (fun s ω => u (τ ω + s) ω) :=
  Measurable.comp hu (((predictable hτ).comp measurable_fst).prodMk measurable_snd)

theorem realField {H : ℝ≥0 → Ω → ℝ → ℝ} (hH : SheTheorem.PredictableField F H) :
    SheTheorem.PredictableField (filtration hτ) (fun s ω => H (τ ω + s) ω) :=
  Measurable.comp hH (((predictable hτ).comp measurable_fst).prodMk measurable_snd)

theorem markedField {g : Ω × Stable.Point → ℝ} (hg : Stable.MarkedPredictable F g) :
    Stable.MarkedPredictable (filtration hτ)
      (fun z => g (z.1,τ z.1 + z.2.1,z.2.2)) :=
  by
    unfold Stable.MarkedPredictable at *
    have hx := Measurable.comp hg (((predictable hτ).comp measurable_fst).prodMk measurable_snd)
    exact hx

theorem adapted {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive F X) :
    Adapted (filtration hτ) (fun s ω => X (τ ω + s) ω) :=
  fun s => measurable_stoppedValue hX (stopping hτ s)

theorem initial_measurable : Measurable[filtration hτ 0] τ := by
  rw [zero hτ]
  apply measurable_of_Ioi
  intro s
  change MeasurableSet[hτ.measurableSpace] {ω | s < τ ω}
  simpa only [WithTop.coe_lt_coe] using hτ.measurableSet_gt' s

theorem add_stopping [F.IsRightContinuous] {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filtration hτ) (fun ω => (σ ω : WithTop ℝ≥0))) :
    IsStoppingTime F (fun ω => ((τ ω + σ ω : ℝ≥0) : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have he : {ω | ((τ ω + σ ω : ℝ≥0) : WithTop ℝ≥0) < ↑t} =
      ⋃ n : ℕ, {ω | (σ ω : WithTop ℝ≥0) < ↑(q n)} ∩
        {ω | ((τ ω + q n : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t} := by
    ext ω
    simp only [WithTop.coe_lt_coe,mem_ofPred_eq,mem_iUnion,mem_inter_iff,WithTop.coe_le_coe]
    constructor
    · intro ht
      have hx : τ ω ≤ t := le_self_add.trans ht.le
      have hl : σ ω < t - τ ω := (lt_tsub_iff_right).mpr (by rwa [add_comm])
      obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between hl
      exact ⟨n,hn,by rw [add_comm]; exact (le_tsub_iff_right hx).mp hn'.le⟩
    · rintro ⟨n,hn,hn'⟩
      exact (add_lt_add_right hn _).trans_le hn'
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (((stopping hτ (q n)).measurableSet _).mp (hσ.measurableSet_lt (q n))).2 t

end Unified.Shift

#print axioms Unified.Shift.stopping
#print axioms Unified.Shift.zero
#print axioms Unified.Shift.const
#print axioms Unified.Shift.complete
#print axioms Unified.Shift.rightContinuous
#print axioms Unified.Shift.predictable
#print axioms Unified.Shift.field
#print axioms Unified.Shift.realField
#print axioms Unified.Shift.markedField
#print axioms Unified.Shift.adapted
#print axioms Unified.Shift.initial_measurable
#print axioms Unified.Shift.add_stopping
