import Unified.MildShift

/-! Composition of the original filtration shifted by two finite stops. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] {τ σ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hσ : IsStoppingTime (filtration hτ) (fun ω => (σ ω : WithTop ℝ≥0)))

/-- Information available at the second stop on the shifted clock is precisely
the information at the sum of the stops on the original clock. -/
theorem measurableSpace_compose :
    hσ.measurableSpace = (add_stopping hτ hσ).measurableSpace := by
  have hi : (⨆ t, filtration hτ t) = ⨆ t, F t :=
    le_antisymm (iSup_le fun t => (stopping hτ t).measurableSpace_le')
      (iSup_mono (le_filtration hτ))
  apply le_antisymm
  · intro A hA
    obtain ⟨ha,hb⟩ := (hσ.measurableSet A).mp hA
    rw [hi] at ha
    refine ((add_stopping hτ hσ).measurableSet A).mpr ⟨ha,fun t => ?_⟩
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq]
    refine MeasurableSpace.measurableSet_iInf.mpr fun r =>
      MeasurableSpace.measurableSet_iInf.mpr fun hr => ?_
    let q := denseSeq ℝ≥0
    let B (n : ℕ) := A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ ↑(q n)} ∩
        {ω | ((τ ω + q n : ℝ≥0) : WithTop ℝ≥0) ≤ ↑r}
    have hB (n : ℕ) : MeasurableSet[F r] (B n) :=
      (((stopping hτ (q n)).measurableSet _).mp (hb (q n))).2 r
    let D := {ω | ((τ ω + σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ↑t}
    have he : A ∩ D = (⋃ n, B n) ∩ D := by
      ext ω
      simp only [B,D,mem_inter_iff,mem_ofPred_eq,mem_iUnion,WithTop.coe_le_coe]
      constructor
      · rintro ⟨hw,ht⟩
        have hx : τ ω ≤ r := le_self_add.trans (ht.trans hr.le)
        have hl : σ ω < r - τ ω := lt_tsub_iff_right.mpr (by rw [add_comm]; exact ht.trans_lt hr)
        obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between hl
        exact ⟨⟨n,⟨hw,hn.le⟩,by rw [add_comm]; exact (le_tsub_iff_right hx).mp hn'.le⟩,ht⟩
      · rintro ⟨⟨_,⟨hw,_⟩,_⟩,ht⟩
        exact ⟨hw,ht⟩
    change MeasurableSet[F r] (A ∩ D)
    rw [he]
    exact (MeasurableSet.iUnion hB).inter (F.mono hr.le _ (add_stopping hτ hσ t))
  · intro A hA
    refine (hσ.measurableSet A).mpr ⟨?_,fun t => ?_⟩
    · rw [hi]
      exact (add_stopping hτ hσ).measurableSpace_le' _ hA
    have h := (add_stopping hτ hσ).measurableSet_inter_le (stopping hτ t) A hA
    rw [(add_stopping hτ hσ).measurableSpace_min (stopping hτ t)] at h
    have he := (show _ ≤ (stopping hτ t).measurableSpace from inf_le_right) _ h
    change MeasurableSet[(stopping hτ t).measurableSpace] (A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ ↑t})
    simpa only [WithTop.coe_le_coe,add_le_add_iff_left] using he

theorem filtration_compose :
    filtration hσ = filtration (add_stopping hτ hσ) := by
  refine Filtration.ext (funext fun t => ?_)
  change (stopping hσ t).measurableSpace = (stopping (add_stopping hτ hσ) t).measurableSpace
  rw [measurableSpace_compose hτ (stopping hσ t)]
  simp only [IsStoppingTime.measurableSpace,add_assoc]

end Unified.Shift
