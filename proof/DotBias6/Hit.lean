import DotBias6.StopLaw
import Unified.TailHit

/-! An open first crossing is a stopping time. At almost every deterministic
level it is strictly preceded by values below the level. The exceptional
set is controlled by the laws of countably many past suprema. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {Z V : ℝ≥0 → Ω → ℝ}
  {a b T : ℝ≥0} {r l : ℝ}

def crossAt (V : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ≥0 :=
  Function.hittingBtwn (fun t => V t ω) (Ioi r) a b

theorem dense_above {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    {t s : ℝ≥0} (ht : t < s) (h : r < f t) :
    ∃ j, t < denseSeq ℝ≥0 j ∧ denseSeq ℝ≥0 j < s ∧ r < f (denseSeq ℝ≥0 j) := by
  obtain ⟨d,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hf t).tendsto.eventually (lt_mem_nhds h))
  obtain ⟨_,⟨j,rfl⟩,hj,hj'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min hd ht)
  exact ⟨j,hj,(lt_min_iff.mp hj').2,he ⟨hj,(lt_min_iff.mp hj').1⟩⟩

theorem first_stop [F.IsComplete P] [F.IsRightContinuous]
    (ha : ∀ t, a ≤ t → Measurable[F t] (V t))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => V t ω)) (b : ℝ≥0) (r : ℝ) :
    IsStoppingTime F (fun ω => (crossAt V a b r ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro i
  simp only [WithTop.coe_lt_coe]
  by_cases h : i ≤ b
  · let q := denseSeq ℝ≥0
    have hm : MeasurableSet[F i] (⋃ j : ℕ, ⋃ (_ : q j ∈ Ico a i), {ω | r < V (q j) ω}) :=
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
        F.mono hj.2.le _ (measurableSet_lt measurable_const (ha _ hj.1))
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
    apply eventuallyEqSet_iff.2
    filter_upwards [hc] with ω hw
    simp only [crossAt,mem_setOf_eq,Function.hittingBtwn_lt_iff h,mem_Ioi,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨s,hs,hv⟩
      obtain ⟨j,hj,hj',he⟩ := dense_above hw hs.2 hv
      exact ⟨j,⟨hs.1.trans hj.le,hj'⟩,he⟩
    · rintro ⟨j,hj,hv⟩
      exact ⟨q j,hj,hv⟩
  · have he (ω : Ω) : crossAt V a b r ω < i :=
      (Function.hittingBtwn_le ..).trans_lt (lt_of_not_ge h)
    simp [he]

theorem first_val {ω : Ω} (hc : IsRightContinuous (fun s => V s ω))
    (ht : crossAt V a b r ω < b) : r ≤ V (crossAt V a b r ω) ω := by
  by_contra! h
  let t := crossAt V a b r ω
  obtain ⟨d,hd,he⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset ht).mp
    ((continuousWithinAt_Ioi_iff_Ici.mp (hc t)).preimage_mem_nhdsWithin (Iio_mem_nhds h))
  obtain ⟨s,hs,hv⟩ := (Function.hittingBtwn_lt_iff (f := fun u => V u ω)
    (A := Ioi r) (t₀ := a) hd.2).mp hd.1
  have hl : t ≤ s := Function.hittingBtwn_le_of_mem hs.1 hv
  exact (show r < V s ω from hv).not_ge (le_of_lt (show V s ω < r from he ⟨hl,hs.2⟩))

def densePeak (Z : ℝ≥0 → Ω → ℝ) (i : ℕ) (ω : Ω) :=
  ⨆ j : ℕ, if denseSeq ℝ≥0 j < denseSeq ℝ≥0 i then ENNReal.ofReal (Z (denseSeq ℝ≥0 j) ω)
    else 0

theorem peak_levels [IsProbabilityMeasure Q] (ha : Adapted F Z) :
    ∀ᵐ l : ℝ ∂volume, ∀ᵐ ω ∂Q, ∀ i, log (densePeak Z i ω).toReal ≠ l := by
  have hm (i : ℕ) : Measurable (fun ω => log (densePeak Z i ω).toReal) := by
    refine Measurable.log (Measurable.ennreal_toReal (Measurable.iSup fun j => ?_))
    by_cases hj : denseSeq ℝ≥0 j < denseSeq ℝ≥0 i
    · simp only [ite_eq_left hj]
      exact ((ha _).mono (F.le _) le_rfl).ennreal_ofReal
    · simp only [ite_eq_right hj]
      exact measurable_const
  have h (i) : ∀ᵐ l : ℝ ∂volume, ∀ᵐ ω ∂Q, log (densePeak Z i ω).toReal ≠ l := by
    have hcnt := Measure.countable_meas_level_set_pos (μ := Q) (hm i)
    filter_upwards [hcnt.ae_notMem volume] with l hl
    exact measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (not_lt.mp hl))
  filter_upwards [ae_all_iff.mpr h] with l hl using ae_all_iff.mpr hl

def threshold (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ↑(crossAt Z 0 T (exp l) ω)

theorem threshold_le (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (l : ℝ) (ω : Ω) :
    threshold Z T l ω ≤ (T : WithTop ℝ≥0) :=
  WithTop.coe_le_coe.mpr (Function.hittingBtwn_le ..)

theorem strict_before [IsProbabilityMeasure P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (T : ℝ≥0) :
    ∀ᵐ l : ℝ ∂volume, ∀ᵐ ω ∂law P Z T,
      ∀ t < (threshold Z T l ω).untopA, log (Z t ω) < l := by
  let Q := law P Z T
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have ha : Adapted F Z := fun t => (hm.1 t).measurable
  filter_upwards [peak_levels (Q := Q) ha] with l hl
  filter_upwards [hl,hc.filter_mono hac.ae_le,positive hm hn hc h0 T] with ω h hw hp t ht
  change t < crossAt Z 0 T (exp l) ω at ht
  have htT : t ≤ T := ht.le.trans (Function.hittingBtwn_le ..)
  obtain ⟨b,hb,hpos⟩ := hp
  apply (Real.log_lt_iff_lt_exp (hb.trans_le (hpos t htT).1)).mpr
  by_contra! hbig
  obtain ⟨_,⟨i,rfl⟩,hi,hi'⟩ := (denseRange_denseSeq ℝ≥0).exists_between ht
  have he : densePeak Z i ω = ENNReal.ofReal (exp l) := by
    apply le_antisymm
    · apply iSup_le
      intro j
      split_ifs with hj
      · exact ENNReal.ofReal_le_ofReal (not_lt.mp
          (Function.notMem_of_lt_hittingBtwn (f := fun s => Z s ω) (A := Ioi (exp l))
            (t₀ := 0) (t₁ := T) bot_le (hj.trans hi')))
      · exact bot_le
    · by_contra! hh
      have hf := lt_trans hh ENNReal.ofReal_lt_top
      have hg : (densePeak Z i ω).toReal < exp l := by
        have := (ENNReal.toReal_lt_toReal hf.ne ENNReal.ofReal_ne_top).mpr hh
        simpa [ENNReal.toReal_ofReal (exp_pos l).le] using this
      obtain ⟨j,_,hj,hj'⟩ := dense_above hw.isRightContinuous hi (hg.trans_le hbig)
      have hv : ENNReal.ofReal (Z (denseSeq ℝ≥0 j) ω) ≤ densePeak Z i ω :=
        le_iSup_of_le j (by rw [ite_eq_left hj])
      exact hj'.not_ge (by
        have hu := ENNReal.toReal_mono hf.ne hv
        rwa [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans hj'.le)] at hu)
  apply h i
  rw [he,ENNReal.toReal_ofReal (exp_pos l).le,Real.log_exp]

#print axioms first_stop
#print axioms strict_before
end DotBias6
