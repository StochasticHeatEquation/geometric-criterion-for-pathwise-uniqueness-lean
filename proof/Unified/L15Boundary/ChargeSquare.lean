import Unified.L15Boundary.CutMean

/-! The likelihood may depend on the entire observation. Its pointwise
bound, nonnegativity and the two unweighted square estimates suffice. -/

open MeasureTheory Set Filter
noncomputable section
namespace SHEUnified.PairFive.Restart

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {A B R : ι → Ω → ℝ} {L M : ℝ}

theorem charge_point (a b r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ M) :
    (∑ i, (r i * a i - b i))^2 ≤ M^2 * (∑ i, a i)^2 + (∑ i, b i)^2 := by
  have non : 0 ≤ ∑ i, r i * a i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hr i).1 (ha i)
  have nb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  have up : (∑ i, r i * a i) ≤ M * ∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i).2 (ha i)
  have sq := mul_self_le_mul_self non up
  rw [Finset.sum_sub_distrib]
  nlinarith only [sq,mul_nonneg non nb]

set_option maxHeartbeats 1500000 in
theorem charge_square
    (ma : ∀ i, Measurable (A i)) (mb : ∀ i, Measurable (B i)) (mr : ∀ i, Measurable (R i))
    (ha : ∀ i, ∀ᵐ z ∂P, 0 ≤ A i z) (hb : ∀ i, ∀ᵐ z ∂P, 0 ≤ B i z)
    (hr : ∀ i, ∀ᵐ z ∂P, 0 ≤ R i z ∧ R i z ≤ M)
    (aa : Integrable (fun z => (∑ i, A i z)^2) P ∧ (∫ z, (∑ i, A i z)^2 ∂P) ≤ L)
    (bb : Integrable (fun z => (∑ i, B i z)^2) P ∧ (∫ z, (∑ i, B i z)^2 ∂P) ≤ L) :
    let J := fun z => ∑ i, (R i z * A i z - B i z)
    Integrable (fun z => (J z)^2) P ∧
    (∫ z, (J z)^2 ∂P) ≤ (M^2+1)*L := by
  let D := fun i z => R i z * A i z - B i z
  let J := fun z => ∑ i, D i z
  have mj : Measurable J :=
    Finset.measurable_fun_sum Finset.univ (f := D)
      (fun i _ => ((mr i).mul (ma i)).sub (mb i))
  have bound : ∀ᵐ z ∂P, (J z)^2 ≤ M^2 * (∑ i, A i z)^2 + (∑ i, B i z)^2 := by
    filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hb,ae_all_iff.mpr hr] with z x y r
    exact charge_point (fun i => A i z) (fun i => B i z) (fun i => R i z) x y r
  have ip := aa.1.const_mul (M^2)
  have iu : Integrable (fun z => M^2 * (∑ i, A i z)^2 + (∑ i, B i z)^2) P := ip.add bb.1
  have ij : Integrable (fun z => (J z)^2) P := by
    refine iu.mono' (mj.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [bound] with z h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h
  refine ⟨ij,(integral_mono_ae ij iu bound).trans ?_⟩
  rw [integral_add ip bb.1,integral_const_mul,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left aa.2 (sq_nonneg M)) bb.2

end SHEUnified.PairFive.Restart
