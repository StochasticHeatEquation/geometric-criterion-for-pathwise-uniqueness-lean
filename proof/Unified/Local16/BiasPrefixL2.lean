import Unified.Local16.PrefixCenter

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
universe v

theorem reverse_l2_prefix {K₀ K ε : ℝ} (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
      {F : Filtration ℝ≥0 m} {J : ℕ} {v : ℕ → ℝ≥0} {f : ℕ → Ω → ℝ},
      Antitone v →
      (∀ i ≥ 1, i ≤ J → Measurable[F (v (i-1))] (f i)) →
      (∀ i w, 0 ≤ f i w) →
      (∀ i ≥ 1, i ≤ J → MemLp (f i) 2 Q ∧ ∫ w, (f i w)^2 ∂Q ≤ K₀) →
      (∀ i ≥ 1, i ≤ J → ∀ᵐ w ∂Q, 0 ≤ Q[f i | F (v i)] w ∧ Q[f i | F (v i)] w ≤ K) →
      Q.real {w | ∀ n, 1 ≤ n → n ≤ J → partialSum f n w ≤ C*(n+1)}ᶜ ≤ ε := by
  let D := 2*K₀+2*K^2
  have hD : 0 ≤ D := by positivity
  obtain ⟨b,hb,hr⟩ := reverse_prefix_bad.{v} (C := D) (δ := 1) hD one_pos he
  refine ⟨1+K+b,by positivity,?_⟩
  intro Ω m Q pr F J v f av mf nn hp he
  let z (i : ℕ) := fun w => f i w-Q[f i | F (v i)] w
  have me (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ J) : Measurable (f i) := (mf i hi hj).mono (F.le _) le_rfl
  have sq (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ J) :
      MemLp (z i) 2 Q ∧ ∫ w, (z i w)^2 ∂Q ≤ D :=
    by
      obtain ⟨hp,hps⟩ := hp i hi hj
      have hμ : MemLp Q[f i | F (v i)] 2 Q := hp.condExp (by norm_num)
      have hs := hp.sub hμ
      refine ⟨hs,?_⟩
      have hm : (∫ w, (Q[f i | F (v i)] w)^2 ∂Q) ≤ K^2 := by
        calc
          _ ≤ ∫ _ : Ω, K^2 ∂Q := by
            apply integral_mono_ae hμ.integrable_sq (integrable_const _)
            filter_upwards [he i hi hj] with w ⟨ha,hb⟩
            exact pow_le_pow_left₀ ha hb 2
          _ = _ := by simp
      calc
        _ ≤ ∫ w, 2*(f i w)^2+2*(Q[f i | F (v i)] w)^2 ∂Q := integral_mono hs.integrable_sq
          ((hp.integrable_sq.const_mul 2).add (hμ.integrable_sq.const_mul 2))
          (fun w => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f i w+Q[f i | F (v i)] w)])
        _ = 2*(∫ w, (f i w)^2 ∂Q)+2*(∫ w, (Q[f i | F (v i)] w)^2 ∂Q) := by
          rw [integral_add (hp.integrable_sq.const_mul 2) (hμ.integrable_sq.const_mul 2),integral_const_mul,integral_const_mul]
        _ ≤ D := by dsimp [D]; linarith
  have mean (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ J) :
      ∀ᵐ w ∂Q, 0 ≤ Q[f i | F (v i)] w ∧ Q[f i | F (v i)] w ≤ K :=
    he i hi hj
  have orth (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ J) :
      ∫ w, z i w*z j w ∂Q = 0 := by
    have hj₁ : 1 ≤ j := hi.trans hij.le
    have hiJ := hij.le.trans hj
    have msub : F (v (j-1)) ≤ F (v i) := F.mono (av (by omega))
    have msub' : F (v j) ≤ F (v i) := F.mono (av hij.le)
    have mz : StronglyMeasurable[F (v i)] (z j) :=
      ((mf j hj₁ hj).stronglyMeasurable.mono msub).sub (stronglyMeasurable_condExp.mono msub')
    have hf := (hp i hi hiJ).1
    have hfi := hf.integrable (by norm_num)
    have zero : Q[z i | F (v i)] =ᵐ[Q] 0 := by
      have h := condExp_sub hfi (integrable_condExp (μ := Q) (f := f i) (m := F (v i))) (F (v i))
      have id := condExp_of_stronglyMeasurable (F.le (v i)) (stronglyMeasurable_condExp (μ := Q) (f := f i) (m := F (v i))) (integrable_condExp (μ := Q) (f := f i) (m := F (v i)))
      filter_upwards [h] with w hw
      change Q[(f i - Q[f i | F (v i)]) | F (v i)] w = 0
      rw [hw,Pi.sub_apply,id,sub_self]
    exact centered_cross_zero (F.le (v i)) (sq i hi hiJ).1 (sq j hj₁ hj).1 mz zero
  have il := prefix_orthogonal_L2 (Q := Q) (J := J) (C := D) (z := z)
    (fun i hi hj => (sq i hi hj).1) (fun i hi hj => (sq i hi hj).2) orth
  have bad := hr il
  have ae : ∀ᵐ w ∂Q, ∀ i, 1 ≤ i → i ≤ J → Q[f i | F (v i)] w ≤ K := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : 1 ≤ i ∧ i ≤ J
    · exact (mean i h.1 h.2).mono fun _ hw _ _ => hw.2
    · exact ae_of_all _ fun _ hi hj => (h ⟨hi,hj⟩).elim
  apply le_trans (b := Q.real {w | ∀ n : ℕ, 1 ≤ n → n ≤ J → |partialSum z n w| ≤ 1*n+b}ᶜ) _ bad
  apply ENNReal.toReal_mono (measure_ne_top Q _)
  apply measure_mono_ae
  filter_upwards [ae] with w hw hbad
  intro hg
  apply hbad
  intro n hn hj
  have e := hg n hn hj
  have hs : partialSum f n w = partialSum z n w + ∑ i ∈ Ioc 0 n, Q[f i | F (v i)] w := by
    unfold partialSum z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have msum : ∑ i ∈ Ioc 0 n, Q[f i | F (v i)] w ≤ K*n := by
    calc
      _ ≤ ∑ i ∈ Ioc 0 n, K := Finset.sum_le_sum fun i hi => hw i (by have := (mem_Ioc.mp hi).1; omega) ((mem_Ioc.mp hi).2.trans hj)
      _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]; ring
  rw [hs]
  have h₁ := (le_abs_self (partialSum z n w)).trans e
  have h₂ : 0 ≤ K := hK
  nlinarith only [h₁,msum,hb,h₂,mul_nonneg hb (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Unified.Local16
#print axioms Unified.Local16.reverse_l2_prefix
