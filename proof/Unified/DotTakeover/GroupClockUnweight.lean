import Unified.DotTakeover.GroupClockSigned

/- The unweighted integral has values in the ambient L² plane. Its
   restriction to Q gives exactly the unweighted identity on the slab.
   Its path maximum in the larger space bounds the requested maximum. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Unified.Local20.SignedCut

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {σ : Ω → SignedMeasure ℝ}
    {b X : Ω → Field} {B N : ℝ} {M : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}

theorem close
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P)
    (hu : Mild P (fun w => restrictHeat (initial σ w)) L X)
    (he : ∀ᵐ w ∂P, ∀ t, restrictHeat (M t w) = L t w)
    (ha : Adapted F M) (hz : ∀ᵐ w ∂P, ∀ s ≤ (0:ℝ≥0), M s w = 0)
    (hmax : (∫⁻ w, Tail.maximum 0 1 M w ∂P) < ∞) : Unweighted P (initial σ) M X := by
  have hm : Integrable (M 1) P := by
    refine ⟨((ha 1).mono (F.le _) le_rfl).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hmax
    filter_upwards [Tail.maximum_eq hz 1] with w hw
    rw [hw]
    exact le_iSup₂_of_le 1 le_rfl le_rfl
  have h := unweight_eq hu he
  refine ⟨h,hmax,hm,?_,?_⟩
  · filter_upwards [h] with w hw
    exact ((Lp.memLp (initial σ w + M 1 w)).mono_measure slab_le).ae_eq hw
  · refine lt_of_le_of_lt (lintegral_mono_ae
      (g := fun w => ‖initial σ w‖ₑ + ‖M 1 w‖ₑ) ?_) ?_
    · filter_upwards [h] with w hw
      rw [← eLpNorm_congr_ae hw]
      refine (eLpNorm_mono_measure _ slab_le).trans ?_
      rw [← Lp.eNorm_def]
      exact eNorm_add_le _ _
    · rw [lintegral_add_right _ (((ha 1).mono (F.le _) le_rfl).eNorm)]
      exact ENNReal.add_lt_top.mpr ⟨initial_mean hi,hm.hasFiniteIntegral⟩

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [F.IsComplete P] [F.IsRightContinuous]

/-- No measurability of the chosen Jordan decomposition is required.
    In particular this applies to every initial-past measurable start. -/
theorem truncated_weighted_white {W : WhiteNoise P F}
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X)
    (hu : Mild P (fun w => restrictHeat (initial σ w)) L X)
    (hl : Tail.Walsh W e (driver_pred (linear_pred pb px))
      (weighted_finite (by norm_num) le_rfl pb px hb hx) L) :
    ∃ M, Tail.Walsh W Conv.basis (raw_pred (linear_pred pb px))
      (signed_clock (by norm_num) le_rfl pb px hb hx).1 M ∧
      Unweighted P (initial σ) M X ∧ (∀ᵐ w ∂P, ∀ t, restrictHeat (M t w) = L t w) := by
  have hc := signed_clock (by norm_num : (1:ℝ)<2) le_rfl pb px hb hx
  obtain ⟨M,j⟩ := Tail.walsh_exists Conv.basis W (raw_pred (linear_pred pb px)) hc.1
  have he := walsh_commute (p := linear_pred pb px) j hl
  refine ⟨M,j,close hi hu he j.1 j.zero ?_,he⟩
  have hm := j.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.2)

theorem truncated_weighted_jump {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X)
    (hu : Mild P (fun w => restrictHeat (initial σ w)) L X)
    (hl : Tail.Jump e D (driver (linearInput b X)) 0 1 univ L) :
    ∃ M, Tail.Jump Conv.basis D (rawDriver (linearInput b X)) 0 1 univ M ∧
      Unweighted P (initial σ) M X ∧ (∀ᵐ w ∂P, ∀ t, restrictHeat (M t w) = L t w) := by
  have hc := signed_clock α.property.1 α.property.2.le pb px hb hx
  have hf := weighted_finite α.property.1 α.property.2.le pb px hb hx
  have p := linear_pred pb px
  obtain ⟨M,j⟩ := Tail.jump_exists Conv.basis D (raw_pred p) MeasurableSet.univ hc.1
  have he := jump_commute p hc.1 hf j hl
  refine ⟨M,j,close hi hu he j.1 j.zero ?_,he⟩
  have hm := j.moment (raw_pred p) MeasurableSet.univ (G := univ) MeasurableSet.univ
    (q := 1) le_rfl α.property.1
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.2)

end Unified.Local20.SignedCut
#check @Unified.Local20.SignedCut.truncated_weighted_white
#check @Unified.Local20.SignedCut.truncated_weighted_jump
#print Unified.Local20.Unweighted
#print axioms Unified.Local20.SignedCut.close
#print axioms Unified.Local20.SignedCut.truncated_weighted_white
#print axioms Unified.Local20.SignedCut.truncated_weighted_jump
