import K3JointCompact

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}

theorem cut_both (g : Fin 2 → Ω → ℝ → ℝ)
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (hi : ∀ i, ∀ᵐ w ∂P, Integrable (g i w) ∧ 0 ≤ᵐ[volume] g i w)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ (A : Set (ℝ → ℝ)) (M : ℝ) (E : Set Ω), 0 ≤ M ∧ MeasurableSet[F r] E ∧
      P E ≠ 0 ∧ P.real Eᶜ < τ / 2 ∧ localCompact A ∧
      (∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M) ∧
      ∀ i, ∀ᵐ w ∂P, w ∈ E → g i w ∈ A := by
  let ε := min (τ/4) (1/2)
  have ep : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨A,M,E,hm,me,small,hc,ha,mem⟩ :=
    @joint_compact Ω (F r) (P.trim (F.le r))
      ⟨by rw [trim_measurableSet_eq (F.le r) (@MeasurableSet.univ Ω (F r)),measure_univ]⟩ g mg _ (ENNReal.ofReal_pos.mpr ep)
  rw [trim_measurableSet_eq (F.le r) me.compl] at small
  have b : P.real Eᶜ ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top small).trans_eq (ENNReal.toReal_ofReal ep.le)
  refine ⟨A,M,E,hm,me,?_,by linarith [b.trans (min_le_left _ _)],hc,ha,?_⟩
  · intro he
    have h := b.trans (min_le_right _ _)
    rw [measureReal_def,measure_compl (F.le _ _ me) (measure_ne_top P _),he] at h
    norm_num at h
  intro i
  exact (hi i).mono fun w hw he => mem i w he hw.1 hw.2

theorem white_past_mass (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f))
    (δ : ℝ≥0) (me : MeasurableSet[F r] E) :
    law P (commonW W sf r δ) E = P E := by
  obtain ⟨pos,ml,h⟩ := commonW_spec W sf r δ
  have i : Integrable (commonW W sf r δ) P := by
    by_contra bad
    have e := (h univ MeasurableSet.univ).1
    rw [setIntegral_univ,integral_undef bad] at e
    simp at e
  rw [Theory05.Walsh.law,withDensity_apply _ (F.le _ _ me),← ofReal_integral_eq_lintegral_ofReal
    i.integrableOn (ae_of_all _ fun w => (pos w).le),(h E me).1,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P E)]

theorem discard [IsProbabilityMeasure Q] {B : Set Ω} {τ : ℝ}
    (small : Q.real Eᶜ < τ / 2)
    (b : Q.real (B ∩ E) ≤ τ/2) : Q.real B < τ := by
  have hs : B ⊆ (B ∩ E) ∪ Eᶜ := by
    intro w hw
    by_cases h : w ∈ E
    · exact Or.inl ⟨hw,h⟩
    exact Or.inr h
  exact lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _)) (by linarith)

theorem discard_cond [IsProbabilityMeasure Q] {B : Set Ω} {τ : ℝ}
    (me : MeasurableSet E) (pe : Q E ≠ 0)
    (small : Q.real Eᶜ < τ / 2)
    (b : (Q[|E]).real B < τ/2) : Q.real B < τ := by
  apply discard small
  have eq : Q.real (B ∩ E) = Q.real E * (Q[|E]).real B := by
    simp only [measureReal_def,cond_apply me,ENNReal.toReal_mul,ENNReal.toReal_inv]
    rw [inter_comm,← mul_assoc,mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨pe,measure_ne_top Q E⟩),one_mul]
  rw [eq]
  exact (mul_le_of_le_one_left measureReal_nonneg
    ((measureReal_mono (subset_univ E)).trans_eq (by simp))).trans b.le

#print axioms cut_both
#print axioms white_past_mass
#print axioms discard
#print axioms discard_cond
end SHEUnified.K3.Fixed