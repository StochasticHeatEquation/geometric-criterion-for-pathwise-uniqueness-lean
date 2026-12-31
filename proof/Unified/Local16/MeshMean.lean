import Unified.Local16.CaptureAll
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.Basic

/-! Conditional orthogonality and the expected energy of a deterministic
mesh. Every test event is in the filtration at the left endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Q : Measure Ω} [IsFiniteMeasure Q] {s t : ℝ≥0} {B : Set Ω}
  {L : ℝ≥0 → Ω → ℝ}

theorem mg_cross (hm : Martingale L F Q) (hs : MemLp (L s) 2 Q)
    (ht : MemLp (L t) 2 Q) (hst : s ≤ t) (hb : MeasurableSet[F s] B) :
    (∫ ω in B, L s ω * L t ω ∂Q) = ∫ ω in B, (L s ω)^2 ∂Q := by
  have hi : Integrable (L s * L t) Q := memLp_one_iff_integrable.mp (hs.mul ht)
  have he : Q[L s * L t | F s] =ᵐ[Q] L s * L s :=
    (condExp_mul_of_stronglyMeasurable_left (hm.1 s) hi (hm.integrable t)).trans
      (EventuallyEq.rfl.mul (hm.condExp_ae_eq hst))
  simp only [sq]
  exact (setIntegral_condExp (F.le s) hi hb).symm.trans
    (integral_congr_ae (ae_restrict_of_ae he))

theorem mg_square (hm : Martingale L F Q) (hs : MemLp (L s) 2 Q)
    (ht : MemLp (L t) 2 Q) (hst : s ≤ t) (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (L t ω - L s ω)^2 ∂Q) =
      (∫ ω in B, (L t ω)^2 ∂Q) - ∫ ω in B, (L s ω)^2 ∂Q := by
  have hi : Integrable (fun ω => L s ω * L t ω) Q := memLp_one_iff_integrable.mp (hs.mul ht)
  have h₁ := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
  have h₂ := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hj : Integrable (fun ω => (L t ω)^2 - 2 * (L s ω * L t ω)) Q :=
    h₂.sub (hi.const_mul 2)
  have he (ω) : (L t ω - L s ω)^2 = (L t ω)^2 - 2 * (L s ω * L t ω) + (L s ω)^2 := by ring
  simp_rw [he]
  rw [integral_add hj.integrableOn h₁.integrableOn,
    integral_sub h₂.integrableOn (hi.integrableOn.const_mul 2),
    integral_const_mul,mg_cross hm hs ht hst hb]
  ring

omit [IsFiniteMeasure Q] in
theorem mesh_meas (hm : Martingale L F Q) (s t : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => meshSum (fun r => L r ω) s t n) := by
  have h (r) : Measurable (L r) := (hm.1 r).measurable.mono (F.le r) le_rfl
  exact Finset.measurable_fun_sum _ fun k _ => (((h (mesh s t n (k+1))).sub (h (mesh s t n k))).pow_const 2).ennreal_ofReal

theorem mesh_mean (hm : Martingale L F Q) (hi : ∀ r ≤ t, MemLp (L r) 2 Q)
    (hst : s ≤ t) (hb : MeasurableSet[F s] B) (n : ℕ) :
    (∫⁻ ω in B, meshSum (fun r => L r ω) s t n ∂Q) =
      ENNReal.ofReal (∫ ω in B, (L t ω - L s ω)^2 ∂Q) := by
  let u := mesh s t n
  let V := fun k => ∫ ω in B, (L (u k) ω)^2 ∂Q
  have h (k) : Measurable (L (u k)) := (hm.1 (u k)).measurable.mono (F.le _) le_rfl
  have hh (k) := hi (u k) (mesh_mem hst n k).2
  have he (k : ℕ) : (∫⁻ ω in B, meshSquare (fun r => L r ω) s t n k ∂Q) =
      ENNReal.ofReal (V (k+1) - V k) ∧ 0 ≤ V (k+1) - V k := by
    have h₁ := mesh_mono s t n (Nat.le_succ k)
    have h₂ := F.mono (mesh_mem hst n k).1 _ hb
    have h₃ := (hh (k+1)).sub (hh k)
    have h₄ : Integrable (fun ω => (L (u (k+1)) ω - L (u k) ω)^2) Q :=
      (memLp_two_iff_integrable_sq h₃.aestronglyMeasurable).mp h₃
    have h₅ : 0 ≤ᵐ[Q.restrict B] (fun ω => (L (u (k+1)) ω - L (u k) ω)^2) :=
      ae_of_all _ fun _ => sq_nonneg _
    unfold V
    rw [← mg_square hm (hh k) (hh (k+1)) h₁ h₂]
    exact ⟨(ofReal_integral_eq_lintegral_ofReal h₄.integrableOn h₅).symm,integral_nonneg_of_ae h₅⟩
  unfold meshSum
  rw [lintegral_finsetSum _ (fun k _ => show Measurable
    (fun ω => meshSquare (fun r => L r ω) s t n k) from
      (((h (k+1)).sub (h k)).pow_const 2).ennreal_ofReal)]
  simp_rw [fun k => (he k).1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (he k).2),Finset.sum_range_sub,
    mg_square hm (hi _ hst) (hi _ le_rfl) hst hb]
  simp only [V,u,mesh_zero hst,mesh_end]

end Unified.Local16
