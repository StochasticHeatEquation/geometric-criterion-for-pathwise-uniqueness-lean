import G19RotGram
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
open Theory05.Walsh (mask mask_pred Global)
open Theory05.Walsh.Noise (global_mask After EventLaw)
open scoped symmDiff
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}
variable {r z H K : Scalar Ω}

theorem rot_lpsum {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (g : Fin n → Lp ℝ 2 μ) (c : Fin n → ℝ) :
    (⇑(∑ i, c i • g i)) =ᵐ[μ] fun w => ∑ i, c i * g i w := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • g i),
    ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (g i)] with w he hh
  rw [he,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hh i

theorem rotHalf_sum (W : WhiteNoise P F) (hr : RotWeight F r)
    (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    (⇑(predictableIntegral W (rotMul_pred (rotMask_pred F D c) hr)
      (rotMul_mem (rotMask_pred F D c) (rotMask_mem P D c) hr))) =ᵐ[P]
      fun w => ∑ i, c i * rotHalf W hr (D i) w := by
  let g := fun i => rotMul_mem (mask_pred F (D i)) (global_mask P (D i)) hr
  let msk := rotMul_mem (rotMask_pred F D c) (rotMask_mem P D c) hr
  let S := (elementarySubspace P F).topologicalClosure
  let u : Fin n → S := fun i => ⟨(g i).toLp _,(rotMul_pred (mask_pred F (D i)) hr).mem_closure (g i)⟩
  have he : (⟨msk.toLp _,(rotMul_pred (rotMask_pred F D c) hr).mem_closure msk⟩ : S) =
      ∑ i, c i • u i := by
    apply Subtype.ext
    change msk.toLp _ = ((∑ i, c i • u i : S) : FieldL2 P)
    rw [Submodule.coe_sum]
    apply Lp.ext
    refine msk.coeFn_toLp.trans (EventuallyEq.trans ?_
      (rot_lpsum (fun i => (g i).toLp _) c).symm)
    filter_upwards [ae_all_iff.mpr fun i => (g i).coeFn_toLp] with p hp
    simp only [hp,zeroExtendField,rotMul,rotMask]
    by_cases ht : 0 ≤ p.1
    · simp [ht,Finset.sum_mul,mul_assoc]
    simp [ht]
  refine EventuallyEq.trans ?_ (rot_lpsum (fun i => rotHalf W hr (D i)) c)
  unfold predictableIntegral
  rw [he,map_sum]
  simp only [map_smul]
  exact EventuallyEq.rfl

theorem rot_finite (p : whitePair W B) (u : UnitWeights F 2 r z)
    (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    (∫ w, phase (∑ i, c i * rotValue W B u (D i) w) ∂P) =
      normal (Theory05.Levy.gram D c) := by
  obtain ⟨hr,hz⟩ := rot_weights u
  refine Eq.trans ?_ (rot_phase p (rotMul_pred (rotMask_pred F D c) hr)
    (rotMul_mem (rotMask_pred F D c) (rotMask_mem P D c) hr)
    (rotMul_pred (rotMask_pred F D c) hz)
    (rotMul_mem (rotMask_pred F D c) (rotMask_mem P D c) hz) (ae_of_all _ (rotGram u D c)))
  apply integral_congr_ae
  filter_upwards [rotHalf_sum W hr D c,rotHalf_sum B hz D c] with w h1 h2
  simp only [h1,h2,rotValue,mul_add,Finset.sum_add_distrib]

theorem rot_gaussian (p : whitePair W B) (u : UnitWeights F 2 r z)
    (D : Fin n → NoiseSet) (c : Fin n → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = Theory05.Levy.gram D c ∧
      P.map (fun w => ∑ i, c i * rotValue W B u (D i) w) = gaussianReal 0 v := by
  let v : ℝ≥0 := ⟨Theory05.Levy.gram D c,gram_nonneg D c⟩
  let Y := fun w => ∑ i, c i * rotValue W B u (D i) w
  have hY : Measurable Y :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (rotValue_meas W B u _)
  refine ⟨v,rfl,?_⟩
  suffices h : (P.restrict univ).map Y = P univ • gaussianReal 0 v by simpa using h
  apply gaussian_map hY v
  intro a
  have he := rot_finite p u D (fun i => a * c i)
  have hg : Theory05.Levy.gram D (fun i => a * c i) = a^2 * Theory05.Levy.gram D c := by
    simp only [Theory05.Levy.gram,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hg] at he
  simpa only [Y,show (v:ℝ) = Theory05.Levy.gram D c from rfl,Finset.mul_sum,mul_assoc,
    setIntegral_univ,probReal_univ,Complex.ofReal_one,one_mul] using he

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_lpsum
#print axioms SHEUnified.Group19.Triangle.rot_lpsum
#check @SHEUnified.Group19.Triangle.rotHalf_sum
#print axioms SHEUnified.Group19.Triangle.rotHalf_sum
#check @SHEUnified.Group19.Triangle.rot_finite
#print axioms SHEUnified.Group19.Triangle.rot_finite
#check @SHEUnified.Group19.Triangle.rot_gaussian
#print axioms SHEUnified.Group19.Triangle.rot_gaussian

