import Unified.Local16.BiasPrefixCovariance
import Unified.Local16.PrefixClockAlgebra

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
universe v

theorem regression_covariance {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : MeasurableSpace Ω} (hG : G ≤ m) {f g : Ω → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (hm : StronglyMeasurable[G] g) {r : ℝ} (he : Q[f | G] =ᵐ[Q] fun w => r*g w) :
    ∫ w, f w*g w ∂Q = r*∫ w, (g w)^2 ∂Q := by
  have hprod : Integrable (f*g) Q := hf.integrable_mul hg
  have e := condExp_mul_of_stronglyMeasurable_right hm hprod (hf.integrable (by norm_num))
  have h : Q[f*g | G] =ᵐ[Q] fun w => r*(g w)^2 := by
    filter_upwards [e,he] with w hw hwe
    simp only [Pi.mul_apply] at hw
    rw [hw,hwe]
    ring
  change (∫ w, (f*g) w ∂Q) = _
  rw [← integral_condExp hG (f := f*g),integral_congr_ae h,integral_const_mul]

theorem profile_prefix_regression {K ε : ℝ} (hK : 0 ≤ K) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
      {F : Filtration ℝ≥0 m} {J : ℕ} {p : ℕ → Ω → ℝ},
      (∀ i, i ≤ J → Measurable[F (prefixTime J i)] (p i)) →
      (∀ i, i ≤ J → MemLp (p i) 2 Q ∧ ∫ w, (p i w)^2 ∂Q ≤ K) →
      (∀ i l, i < l → l ≤ J →
        Q[p i | F (prefixTime J l)] =ᵐ[Q] fun w => 1+(1/2:ℝ)^(l-i)*(p l w-1)) →
      Q.real {w | ∀ n, 1 ≤ n → n ≤ J → partialSum p n w ≤ C*(n+1)}ᶜ ≤ ε := by
  let D := 2*K+2
  have hD : 0 ≤ D := by positivity
  obtain ⟨b,hb,h⟩ := reverse_prefix_bad.{v} (C := 4*D) (δ := 1) (by positivity) one_pos he
  refine ⟨2+b,by positivity,?_⟩
  intro Ω m Q pr F J p mp hp eq
  let z (i : ℕ) (w : Ω) := p i w-1
  have hz (i : ℕ) (hi : i ≤ J) : MemLp (z i) 2 Q := (hp i hi).1.sub (memLp_const _)
  have hvar (i : ℕ) (hi : i ≤ J) : ∫ w, (z i w)^2 ∂Q ≤ D := by
    calc
      _ ≤ ∫ w, 2*(p i w)^2+2 ∂Q := integral_mono (hz i hi).integrable_sq
        (((hp i hi).1.integrable_sq.const_mul 2).add (integrable_const _)) (fun w => by dsimp [z]; nlinarith [sq_nonneg (p i w+1)])
      _ = 2*(∫ w, (p i w)^2 ∂Q)+2 := by rw [integral_add ((hp i hi).1.integrable_sq.const_mul 2) (integrable_const _),integral_const_mul,integral_const]; simp
      _ ≤ D := by dsimp [D]; linarith [(hp i hi).2]
  have cov (i j : ℕ) (hi : i ≤ J) (hj : j ≤ J) (hlt : i < j) : ∫ w, z i w*z j w ∂Q ≤ D*(1/2:ℝ)^(j-i) := by
    have hreg : Q[z i | F (prefixTime J j)] =ᵐ[Q] fun w => (1/2:ℝ)^(j-i)*z j w := by
      have e := condExp_sub ((hp i hi).1.integrable (by norm_num)) (integrable_const (1:ℝ)) (F (prefixTime J j))
      have e₁ : Q[(fun _ : Ω => (1:ℝ)) | F (prefixTime J j)] = fun _ => 1 :=
        condExp_of_stronglyMeasurable (F.le _) stronglyMeasurable_const (integrable_const _)
      filter_upwards [e,eq i j hlt hj] with w hw hwe
      change Q[(p i - fun _ => (1:ℝ)) | F (prefixTime J j)] w = _
      rw [hw,Pi.sub_apply,hwe,e₁]
      dsimp [z]
      ring
    rw [regression_covariance (F.le _) (hz i hi) (hz j hj) ((mp j hj).stronglyMeasurable.sub stronglyMeasurable_const) hreg]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hvar j hj) (by positivity)
  have hcov (i j : ℕ) (hi₀ : 1 ≤ i) (hi : i ≤ J) (hj₀ : 1 ≤ j) (hj : j ≤ J) :
      ∫ w, z i w*z j w ∂Q ≤ D*(1/2:ℝ)^(max i j-min i j) := by
    rcases lt_trichotomy i j with hlt|hEq|hgt
    · rw [max_eq_right hlt.le,min_eq_left hlt.le]; exact cov i j hi hj hlt
    · subst j
      simpa [pow_two] using hvar i hi
    · rw [max_eq_left hgt.le,min_eq_right hgt.le]
      simpa only [mul_comm (z i _) (z j _)] using cov j i hj hi hgt
  have hpref := h (prefix_covariance_L2 hD (fun i _ hi => hz i hi) hcov)
  refine (measureReal_mono ?_).trans hpref
  intro w hbad hgood
  apply hbad
  intro n hn hj
  have e : partialSum p n w = partialSum z n w+n := by
    unfold partialSum z
    rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one]
    ring
  rw [e]
  have h' := (le_abs_self (partialSum z n w)).trans (hgood n hn hj)
  nlinarith only [h',hb,mul_nonneg hb (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Unified.Local16
#print axioms Unified.Local16.profile_prefix_regression
