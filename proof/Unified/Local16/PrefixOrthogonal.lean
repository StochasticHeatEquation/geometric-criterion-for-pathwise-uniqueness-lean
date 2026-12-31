import Unified.Local16.L04DyadicPrefixes09
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {z : ℕ → Ω → ℝ} {J : ℕ} {C : ℝ}

theorem centered_cross_zero {G : MeasurableSpace Ω} (hG : G ≤ m)
    {f g : Ω → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (hm : StronglyMeasurable[G] g) (hz : Q[f | G] =ᵐ[Q] 0) :
    ∫ w, f w * g w ∂Q = 0 := by
  have hprod : Integrable (f*g) Q := hf.integrable_mul hg
  have e := condExp_mul_of_stronglyMeasurable_right hm hprod (hf.integrable (by norm_num))
  have zero : Q[f*g | G] =ᵐ[Q] 0 := by
    filter_upwards [e,hz] with w hw hzw
    simp only [Pi.mul_apply,Pi.zero_apply] at hzw hw ⊢
    rw [hw,hzw,zero_mul]
  change (∫ w, (f*g) w ∂Q) = 0
  rw [← integral_condExp hG (f := f*g),integral_congr_ae zero]; simp

theorem prefix_orthogonal_L2
    (hp : ∀ i, 1 ≤ i → i ≤ J → MemLp (z i) 2 Q)
    (hb : ∀ i, 1 ≤ i → i ≤ J → ∫ w, (z i w)^2 ∂Q ≤ C)
    (ho : ∀ i j, 1 ≤ i → i < j → j ≤ J → ∫ w, z i w * z j w ∂Q = 0) :
    IntervalL2 Q z J C := by
  intro s t hs ht
  have hmem (i : ℕ) (hi : i ∈ Finset.Ioc s t) : MemLp (z i) 2 Q :=
    hp i (by have := (Finset.mem_Ioc.mp hi).1; omega) ((Finset.mem_Ioc.mp hi).2.trans ht)
  have him (i j : ℕ) (hi : i ∈ Finset.Ioc s t) (hj : j ∈ Finset.Ioc s t) :
      Integrable (fun w => z i w*z j w) Q := (hmem i hi).integrable_mul (hmem j hj)
  have hf : MemLp (fun w => ∑ i ∈ Finset.Ioc s t, z i w) 2 Q := memLp_finsetSum _ hmem
  refine ⟨hf.integrable_sq,?_⟩
  have eq : (fun w => (∑ i ∈ Finset.Ioc s t, z i w)^2) =
      (fun w => ∑ i ∈ Finset.Ioc s t, ∑ j ∈ Finset.Ioc s t, z i w*z j w) := by
    funext w
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [eq,integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => him i j hi hj))]
  have ee (i : ℕ) (hi : i ∈ Finset.Ioc s t) :
      (∫ w, ∑ j ∈ Finset.Ioc s t, z i w*z j w ∂Q) = ∫ w, (z i w)^2 ∂Q := by
    rw [integral_finsetSum _ (fun j hj => him i j hi hj),Finset.sum_eq_single i]
    · simp only [pow_two]
    · intro j hj hji
      have hp' : 1 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
      have hq' : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
      rcases lt_or_gt_of_ne hji with h|h
      · simpa only [mul_comm] using ho j i hq' h ((Finset.mem_Ioc.mp hi).2.trans ht)
      · exact ho i j hp' h ((Finset.mem_Ioc.mp hj).2.trans ht)
    · exact fun hn => (hn hi).elim
  calc
    _ = ∑ i ∈ Finset.Ioc s t, ∫ w, (z i w)^2 ∂Q := Finset.sum_congr rfl ee
    _ ≤ ∑ i ∈ Finset.Ioc s t, C := Finset.sum_le_sum fun i hi => hb i (by have := (Finset.mem_Ioc.mp hi).1; omega) ((Finset.mem_Ioc.mp hi).2.trans ht)
    _ = _ := by rw [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hs.le]; ring

end Unified.Local16
#print axioms Unified.Local16.centered_cross_zero
#print axioms Unified.Local16.prefix_orthogonal_L2
