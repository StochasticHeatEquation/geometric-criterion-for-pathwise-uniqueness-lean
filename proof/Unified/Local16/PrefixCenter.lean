import Unified.Local16.PrefixTailMoment
import Unified.Local16.PrefixOrthogonal

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : Ω → ℝ} {c : ℝ} {G : MeasurableSpace Ω}

theorem expTail_square_real (hc : 0 < c) (mf : Measurable[m] f) (nn : ∀ w, 0 ≤ f w)
    (hp : MemLp f 2 Q)
    {E : Set Ω} (me : MeasurableSet[m] E)
    (ht : ∀ z ≥ 0, Q (E ∩ {w | z < f w}) ≤ ENNReal.ofReal (Real.exp (-c*z))*Q E) :
    ∫ w in E, (f w)^2 ∂Q ≤ (expTailK c).toReal * Q.real E := by
  have h := expTail_square (m := m) (Q := Q) (c := c) me mf nn ht
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable_sq.integrableOn
    (ae_of_all _ fun w => sq_nonneg (f w))] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (expTailK_finite hc) (measure_ne_top Q E)) h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg (f w)),ENNReal.toReal_mul] at hh
  exact hh

theorem expTail_cond_mean (hc : 0 < c) (hG : G ≤ m) (mf : Measurable[m] f)
    (nn : ∀ w, 0 ≤ f w)
    (ht : ∀ E : Set Ω, MeasurableSet[G] E → ∀ z ≥ 0,
      Q (E ∩ {w | z < f w}) ≤ ENNReal.ofReal (Real.exp (-c*z))*Q E) :
    (∀ᵐ w ∂Q, 0 ≤ Q[f | G] w ∧ Q[f | G] w ≤ 1+(expTailK c).toReal) ∧
      MemLp f 2 Q := by
  have hp := expTail_memLp (m := m) (Q := Q) hc mf nn (fun z hz => by simpa using ht univ MeasurableSet.univ z hz)
  have hi := hp.integrable (by norm_num)
  refine ⟨?_,hp⟩
  have hme : StronglyMeasurable[G] Q[f | G] := stronglyMeasurable_condExp
  have hcent : Q[f | G] ≤ᵐ[Q.trim hG] fun _ => 1+(expTailK c).toReal := by
    apply ae_le_of_forall_setIntegral_le (integrable_condExp.trim hG hme) (integrable_const _)
    intro E hE _
    have he := hG _ hE
    rw [← setIntegral_trim (μ := Q) hG hme hE,← setIntegral_trim (μ := Q) hG (stronglyMeasurable_const (b := 1+(expTailK c).toReal)) hE]
    rw [setIntegral_condExp hG hi hE,setIntegral_const,smul_eq_mul]
    have h := expTail_square_real (m := m) (Q := Q) hc mf nn hp he (ht E hE)
    calc
      _ ≤ ∫ w in E, (1+(f w)^2) ∂Q := integral_mono hi.integrableOn ((integrable_const _).add hp.integrable_sq.integrableOn) (fun w => by nlinarith [sq_nonneg (f w-1)])
      _ = Q.real E + ∫ w in E, (f w)^2 ∂Q := by rw [integral_add (integrable_const _) hp.integrable_sq.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ _ := by linarith [h]
  filter_upwards [condExp_nonneg (m := G) (ae_of_all Q nn),ae_le_of_ae_le_trim hcent] with w h₁ h₂
  exact ⟨h₁,h₂⟩

theorem centered_sq_bound (hc : 0 < c) (hG : G ≤ m)
    (mf : Measurable[m] f) (nn : ∀ w, 0 ≤ f w)
    (ht : ∀ E : Set Ω, MeasurableSet[G] E → ∀ z ≥ 0,
      Q (E ∩ {w | z < f w}) ≤ ENNReal.ofReal (Real.exp (-c*z))*Q E) :
    MemLp (fun w => f w-Q[f | G] w) 2 Q ∧
      ∫ w, (f w-Q[f | G] w)^2 ∂Q ≤
        2*(expTailK c).toReal+2*(1+(expTailK c).toReal)^2 := by
  obtain ⟨he,hp⟩ := expTail_cond_mean (m := m) (Q := Q) hc hG mf nn ht
  have hμ : MemLp Q[f | G] 2 Q := hp.condExp (by norm_num)
  have hs := hp.sub hμ
  refine ⟨hs,?_⟩
  have hsq := expTail_square_real (m := m) (Q := Q) hc mf nn hp MeasurableSet.univ (ht univ MeasurableSet.univ)
  rw [Measure.restrict_univ,probReal_univ,mul_one] at hsq
  have hmean : (∫ w, (Q[f | G] w)^2 ∂Q) ≤ (1+(expTailK c).toReal)^2 := by
    calc
      _ ≤ ∫ _ : Ω, (1+(expTailK c).toReal)^2 ∂Q := by
        apply integral_mono_ae hμ.integrable_sq (integrable_const _)
        filter_upwards [he] with w ⟨ha,hb⟩
        exact pow_le_pow_left₀ ha hb 2
      _ = _ := by simp
  calc
    _ ≤ ∫ w, 2*(f w)^2+2*(Q[f | G] w)^2 ∂Q := integral_mono hs.integrable_sq
        ((hp.integrable_sq.const_mul 2).add (hμ.integrable_sq.const_mul 2)) (fun w => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f w+Q[f | G] w)])
    _ = 2*(∫ w, (f w)^2 ∂Q)+2*(∫ w, (Q[f | G] w)^2 ∂Q) := by
      rw [integral_add (hp.integrable_sq.const_mul 2) (hμ.integrable_sq.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by linarith

end Unified.Local16
#print axioms Unified.Local16.centered_sq_bound
