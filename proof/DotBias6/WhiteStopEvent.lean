import DotBias6.WhiteLogCut
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X Y Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open Unified.Local16
variable {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

theorem cut_meas (hs : IsStoppingTime F σ) (ha : Adapted F (stoppedProcess Y σ)) (t : ℝ≥0) :
    Measurable[((isStoppingTime_const F t).min hs).measurableSpace] (stoppedProcess Y σ t) := by
  intro B hB
  refine ⟨le_iSup F t _ (ha t hB),fun r => ?_⟩
  rcases le_or_gt t r with h|h
  · exact (F.mono h _ (ha t hB)).inter (((isStoppingTime_const F t).min hs) r)
  · have he : (stoppedProcess Y σ t ⁻¹' B) ∩
        {ω | min (t : WithTop ℝ≥0) (σ ω) ≤ ↑r} =
        (stoppedProcess Y σ r ⁻¹' B) ∩ {ω | σ ω ≤ ↑r} := by
      ext ω
      simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,min_le_iff,
        (WithTop.coe_lt_coe.mpr h).not_ge,false_or]
      by_cases h' : σ ω ≤ (r:WithTop ℝ≥0)
      · rw [stoppedProcess_eq_of_ge h',stoppedProcess_eq_of_ge
          (h'.trans (WithTop.coe_le_coe.mpr h.le))]
      · constructor <;> rintro ⟨_,u⟩ <;> exact (h' u).elim
    rw [he]
    exact (ha r hB).inter (hs r)

theorem live_event (hs : IsStoppingTime F σ) (hst : s ≤ t)
    {E : Set Ω} (he : MeasurableSet[F s] E) :
    MeasurableSet[((isStoppingTime_const F t).min hs).measurableSpace]
      (E ∩ {ω | ¬σ ω ≤ ↑s}) := by
  have hm : MeasurableSet[F s] (E ∩ {ω | ¬σ ω ≤ ↑s}) := he.inter (hs s).compl
  refine ⟨le_iSup F s _ hm,fun r => ?_⟩
  rcases le_or_gt s r with h|h
  · exact (F.mono h _ hm).inter (((isStoppingTime_const F t).min hs) r)
  · have hu : (E ∩ {ω | ¬σ ω ≤ ↑s}) ∩ {ω | min (t:WithTop ℝ≥0) (σ ω) ≤ ↑r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨⟨_,hw⟩,hu⟩
      exact hw ((min_le_iff.mp hu).resolve_left (WithTop.coe_lt_coe.mpr
        (h.trans_le hst)).not_ge |>.trans (WithTop.coe_le_coe.mpr h.le))
    rw [hu]
    exact @MeasurableSet.empty Ω (F r)

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem cut_shift (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun r => Z r ω))
    (hs : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ ↑T)
    (ha : Adapted F (stoppedProcess Y σ)) (t : ℝ≥0) :
    let Q := Bias.law P Z T
    let D := stoppedProcess Z σ
    let V := stoppedProcess Y σ
    (Integrable (V t) Q ↔ Integrable (fun ω => D t ω * V t ω) P) ∧
      ∀ s ≤ t, ∀ E : Set Ω, MeasurableSet[F s] E →
        let A := E ∩ {ω | ¬σ ω ≤ ↑s}
        (∫ ω in A, V t ω ∂Q) = ∫ ω in A, D t ω * V t ω ∂P := by
  intro Q D V
  have hσ := (isStoppingTime_const F t).min hs
  have hT (ω) : min (t:WithTop ℝ≥0) (σ ω) ≤ ↑T := (min_le_right ..).trans (ht ω)
  have hu := cut_meas hs ha t
  refine ⟨(stop_transfer hm hn hc hσ hT hu).1,?_⟩
  intro s hst E hE A
  have hA := live_event hs hst hE
  have hA' : MeasurableSet A := hσ.measurableSpace_le _ hA
  have h := (stop_transfer hm hn hc hσ hT (hu.indicator hA)).2
  rw [← integral_indicator hA',← integral_indicator hA']
  refine h.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  change D t ω * A.indicator (V t) ω = A.indicator (fun x => D t x * V t x) ω
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω,indicator_of_mem hω]
  · rw [indicator_of_notMem hω,indicator_of_notMem hω,mul_zero]

#print axioms cut_shift
end DotBias6
