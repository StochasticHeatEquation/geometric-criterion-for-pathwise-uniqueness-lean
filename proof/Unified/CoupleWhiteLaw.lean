import Unified.CoupleWhiteCode

/-! The whole Gaussian input law is independent of the filtered realization.
The argument uses finite linear combinations for the Gram law and projects
to finite cylinders for arbitrary arrays, including uncountable ones. -/
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    (W : WhiteNoise P F) (V : WhiteNoise Q G) {ι : Type*}

theorem white_finite_law [Fintype ι] (A : ι → NoiseSet) :
    P.map (fun ω i => W.value (A i) ω) = Q.map (fun z i => V.value (A i) z) := by
  classical
  apply Measure.ext_of_charFunDual
  ext L : 1
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (show Measurable (fun ω i => W.value (A i) ω) from
      measurable_pi_iff.mpr fun _ => W.measurable _),
    Measure.map_map L.continuous.measurable (show Measurable (fun z i => V.value (A i) z) from
      measurable_pi_iff.mpr fun _ => V.measurable _)]
  let e := (Fintype.equivFin ι).symm
  let c (i : Fin (Fintype.card ι)) := L (Pi.single (e i) 1)
  have he (x : ι → ℝ) : L x = ∑ i, c i * x (e i) := by
    have hd : x = ∑ i, x (e i) • Pi.single (e i) (1:ℝ) := by
      rw [show (∑ i, x (e i) • Pi.single (e i) (1:ℝ)) =
        ∑ i, x i • Pi.single i (1:ℝ) from e.sum_comp (fun i => x i • Pi.single i (1:ℝ))]
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hd,map_sum]
    simp only [map_smul,smul_eq_mul,c,mul_comm]
  obtain ⟨v,hv,h⟩ := W.gaussian _ (fun i => A (e i)) c
  obtain ⟨v',hv',h'⟩ := V.gaussian _ (fun i => A (e i)) c
  have hw : L ∘ (fun ω i => W.value (A i) ω) =
      fun ω => ∑ i, c i * W.value (A (e i)) ω := funext fun _ => he _
  have hu : L ∘ (fun z i => V.value (A i) z) =
      fun z => ∑ i, c i * V.value (A (e i)) z := funext fun _ => he _
  rw [hw,hu,h,h',show v = v' from NNReal.eq (hv.trans hv'.symm)]

theorem white_array_law (A : ι → NoiseSet) :
    P.map (fun ω i => W.value (A i) ω) = Q.map (fun z i => V.value (A i) z) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    P.map (fun ω (j : J) => W.value (A j.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (fun ω i => W.value (A i) ω) from measurable_pi_iff.mpr fun _ => W.measurable _)]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (fun z i => V.value (A i) z) from measurable_pi_iff.mpr fun _ => V.measurable _)]
    exact white_finite_law V W (fun j : J => A j.val)

theorem whiteCode_law :
    P.map (whiteCode W) = Q.map (whiteCode V) :=
  white_array_law W V whiteRect

theorem whiteCode_joint_law (A : NoiseSet) :
    P.map (fun ω => (whiteCode W ω,W.value A ω)) =
      Q.map (fun z => (whiteCode V z,V.value A z)) := by
  let π := fun y : NoiseSet → ℝ => (fun i => y (whiteRect i),y A)
  have hm : Measurable π :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (whiteRect i)).prodMk (measurable_pi_apply A)
  have h := congrArg (Measure.map π) (white_array_law W V id)
  rw [Measure.map_map hm (measurable_pi_iff.mpr fun _ => W.measurable _),
    Measure.map_map hm (measurable_pi_iff.mpr fun _ => V.measurable _)] at h
  exact h

end Unified.Couple
