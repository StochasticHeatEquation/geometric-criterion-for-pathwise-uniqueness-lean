import Unified.Local16.CountDerivative

/-! Conditional variance identity by differentiating under the integral.
The charge is allowed to depend on the outcome. -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Local16.CountMoment

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

theorem zero_mean {U V : ℝ → Ω → ℝ} {G : Ω → ℝ} {m : ℝ}
    (hu : ∀ r < 1, Integrable (U r) Q ∧ (∫ ω, U r ω ∂Q) = m)
    (hv : ∀ r < 1, AEStronglyMeasurable (V r) Q)
    (hg : Integrable G Q) (hle : ∀ ω r, r < 1 → ‖V r ω‖ ≤ G ω)
    (hd : ∀ ω r, HasDerivAt (fun t => U t ω) (V r ω) r)
    (r : ℝ) (hr : r < 1) : Integrable (V r) Q ∧ (∫ ω, V r ω ∂Q) = 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := U) (F' := V)
    (Iio_mem_nhds hr)
    ((eventually_lt_nhds hr).mono fun t ht => (hu t ht).1.aestronglyMeasurable)
    (hu r hr).1 (hv r hr) (ae_of_all Q hle) hg (ae_of_all Q fun ω t _ => hd ω t)
  have hc : HasDerivAt (fun t => ∫ ω, U t ω ∂Q) 0 r :=
    (hasDerivAt_const r m).congr_of_eventuallyEq
      ((eventually_lt_nhds hr).mono fun t ht => (hu t ht).2)
  exact ⟨h.1,h.2.unique hc⟩

theorem count_variance {X A : Ω → ℝ} {K m : ℝ}
    (hx : Measurable X) (ha : Measurable A) (hi : Integrable A Q)
    (h₁ : ∀ ω, 0 ≤ X ω) (h₂ : ∀ ω, 0 ≤ A ω) (hk : ∀ ω, A ω ≤ K)
    (h : ∀ r, Integrable (fun ω => term r (X ω) (A ω)) Q ∧
      (∫ ω, term r (X ω) (A ω) ∂Q) = m) :
    Integrable (fun ω => (X ω - A ω)^2) Q ∧
      (∫ ω, (X ω - A ω)^2 ∂Q) = ∫ ω, A ω ∂Q := by
  let G ω := envelope K (X ω)
  have hg : Integrable G Q := by
    let R := (1 + 2*exp 1)*K + (exp 3 - 1)*K
    refine ((h 3).1.const_mul (2 * exp R)).mono'
      (show Measurable G by unfold G envelope; fun_prop).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    unfold G envelope term
    rw [Real.norm_of_nonneg (by positivity),mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    unfold R
    have he : 0 ≤ exp 3 - 1 := by linarith [add_one_le_exp 3]
    linarith [mul_le_mul_of_nonneg_left (hk ω) he]
  have hfirst := zero_mean (U := fun r ω => term r (X ω) (A ω))
    (V := fun r ω => first r (X ω) (A ω)) (m := m) (fun r _ => h r)
    (fun r _ => (show Measurable (fun ω => first r (X ω) (A ω)) by
      unfold first term; fun_prop).aestronglyMeasurable) hg
    (fun ω _ hr => (dominate hr (h₁ ω) (h₂ ω) (hk ω)).1)
    (fun ω r => dterm r (X ω) (A ω))
  obtain ⟨hI,hE⟩ := zero_mean (U := fun r ω => first r (X ω) (A ω))
    (V := fun r ω => second r (X ω) (A ω)) hfirst
    (fun r _ => (show Measurable (fun ω => second r (X ω) (A ω)) by
      unfold second term; fun_prop).aestronglyMeasurable) hg
    (fun ω _ hr => (dominate hr (h₁ ω) (h₂ ω) (hk ω)).2)
    (fun ω r => dfirst r (X ω) (A ω)) 0 zero_lt_one
  simp only [second,term,zero_mul,exp_zero,sub_self,one_mul] at hI hE
  have hi' : Integrable (fun ω => (X ω - A ω)^2) Q := by
    exact (hI.add hi).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  rw [integral_sub hi' hi] at hE
  exact ⟨hi',sub_eq_zero.mp hE⟩

end Unified.Local16.CountMoment
