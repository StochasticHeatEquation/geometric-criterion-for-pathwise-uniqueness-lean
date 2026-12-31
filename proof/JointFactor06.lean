import JointRecord06

open MeasureTheory ProbabilityTheory Set Filter Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Group06.Joint
variable {Ω Δ : Type*} {N : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Δ} [IsProbabilityMeasure Q] {X Y : Δ → Ω}

/-- Conditional independence in indicator form with respect to the actual
common input. No standard Borel assumption on the completed space is needed. -/
theorem relative_factor (j : Joining P N Q X Y) {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Q[oneOn (X ⁻¹' A ∩ Y ⁻¹' B) | N.comap X] =ᵐ[Q]
      Q[oneOn (X ⁻¹' A) | N.comap X] * Q[oneOn (Y ⁻¹' B) | N.comap X] := by
  let g := P[oneOn B | N] ∘ X
  have hle : N.comap X ≤ m.comap X := MeasurableSpace.comap_mono j.le
  have hX : @Measurable Δ Ω (N.comap X) N X := measurable_iff_comap_le.mpr le_rfl
  have hgm : StronglyMeasurable[N.comap X] g := stronglyMeasurable_condExp.comp_measurable hX
  have hi : Integrable g Q := integrable_condExp.congr (j.project hb)
  have hY : Q[oneOn (Y ⁻¹' B) | N.comap X] =ᵐ[Q] g := by
    refine (condExp_condExp_of_le hle j.left.measurable.comap_le).symm.trans ?_
    exact (condExp_congr_ae (j.project hb)).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hle.trans j.left.measurable.comap_le) hgm hi))
  have hx := j.left.measurable ha
  have he : Q[oneOn (X ⁻¹' A ∩ Y ⁻¹' B) | m.comap X] =ᵐ[Q] oneOn (X ⁻¹' A) * g := by
    rw [show oneOn (X ⁻¹' A ∩ Y ⁻¹' B) = (X ⁻¹' A).indicator (oneOn (Y ⁻¹' B)) by
      ext z; simp only [oneOn,indicator,mem_inter_iff]; split_ifs <;> grind]
    have hA : MeasurableSet[m.comap X] (X ⁻¹' A) := ⟨A,ha,rfl⟩
    refine (condExp_indicator (int_oneOn (j.right.measurable hb)) hA).trans ?_
    filter_upwards [j.project hb] with z hz
    change _ = _ * g z
    by_cases h : z ∈ X ⁻¹' A <;> simp [oneOn,h,g]
    exact hz
  refine (condExp_condExp_of_le hle j.left.measurable.comap_le).symm.trans
    ((condExp_congr_ae he).trans ((condExp_mul_of_stronglyMeasurable_right hgm
      (integrable_condExp.congr he) (int_oneOn hx)).trans ?_))
  exact EventuallyEq.rfl.mul hY.symm

end Group06.Joint
#print axioms Group06.Joint.relative_factor
