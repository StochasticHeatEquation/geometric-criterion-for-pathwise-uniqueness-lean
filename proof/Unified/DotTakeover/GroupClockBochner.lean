import Unified.DotTakeover.Group13BackResult
import Unified.TailInterface
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/- For each real q in the full range, take the conditional expectation
   of the integrable real q-th power, on the same version of H. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Tail Unified.Local16.ClockRoot
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
noncomputable section
namespace Group13.Back
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x q : ℝ} {r : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}

def increment (H : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (q : ℝ) (w : Ω) :=
  ((maximum r 1 H w).toReal)^q

theorem Result.finite_moment (h : Result P F X μ a γ x H) (hq : 1 ≤ q) (hqa : q < a)
    (hr : r < 1) : (∫⁻ w, maximum r 1 H w ^ q ∂P) < ∞ := by
  have hq' := zero_le_one.trans hq
  have hb := (h.maximal q hq hqa).2.2
  have hc := ENNReal.rpow_lt_top_of_nonneg hq' (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  refine lt_of_le_of_lt (lintegral_mono (g := fun w =>
    (2:ℝ≥0∞)^q * peak (size H) 1 w ^ q) ?_) ?_
  · intro w
    dsimp only
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq']
    exact ENNReal.rpow_le_rpow (Local18.Backward.max_le H hr.le w) hq'
  rw [lintegral_const_mul' _ _ hc.ne]
  exact ENNReal.mul_lt_top hc hb

variable [IsProbabilityMeasure P]

theorem Result.on_history (h : Result P F X μ a γ x H) (hq : 1 ≤ q) (hqa : q < a)
    (hr : r < 1) {G : Set Ω} (hG : MeasurableSet[F r] G) :
    (∫⁻ w in G, maximum r 1 H w ^ q ∂P) ≤
    ∫⁻ w in G, constant a γ q * (1 + ‖H r w‖ₑ^(q*γ)) ∂P := by
  rw [← setLIntegral_condLExp (F.le r) P _ hG]
  exact lintegral_mono_ae (ae_restrict_of_ae ((h.maximal q hq hqa).2.1 r hr))

theorem Result.real_conditional (h : Result P F X μ a γ x H) (hq : 1 ≤ q) (hqa : q < a)
    (hr : r < 1) (hg : 0 ≤ γ) :
    Integrable (increment H r q) P ∧
    P[increment H r q | F r] ≤ᵐ[P] fun w =>
      (constant a γ q).toReal * (1 + H r w^(q*γ)) := by
  obtain ⟨hk,hc,_⟩ := h.maximal q hq hqa
  have hi := h.finite_moment hq hqa hr
  have hm := (maximum_meas h.version.adapted h.version.cadlag r 1).pow_const q
  have he : increment H r q = fun w => (maximum r 1 H w ^ q).toReal := by
    funext w
    exact ENNReal.toReal_rpow _ _
  rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi.ne,?_⟩
  filter_upwards [hc r hr,toReal_condLExp (F r) hm.aemeasurable hi.ne] with w hw hreal
  have hf := (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (zero_le_one.trans hq) hg)
    (by finiteness : ‖H r w‖ₑ ≠ ∞)).ne
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hk
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hf⟩)) hw
  rw [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.one_ne_top hf,ENNReal.toReal_one,
    ← ENNReal.toReal_rpow,Real.eNorm_of_nonneg (h.version.positive r w),
    ENNReal.toReal_ofReal (h.version.positive r w),hreal] at hl
  exact hl

variable [F.IsComplete P] [F.IsRightContinuous] {d : Driver P F a} {c : Scheme a}

theorem backward_clock_real (path : Local16.SchemePath d c γ μ X u) (x : ℝ) :
    ∃ H, Result P F X μ a γ x H ∧ ∀ q : ℝ, 1 ≤ q → q < a →
      ∀ r : ℝ≥0, r < 1 → Integrable (increment H r q) P ∧
      P[increment H r q | F r] ≤ᵐ[P] fun w =>
        (constant a γ q).toReal * (1 + H r w^(q*γ)) := by
  obtain ⟨H,h⟩ := backward_conditional_clock path x
  have hg : 0 ≤ γ := by
    cases d with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W c γ μ X u at path
      exact (by norm_num : (0:ℝ) ≤ 1/2).trans path.range.1
    | @marked α D =>
      change SHEClosed.Actual.Tight.Series.MarkedPath D c γ μ X u at path
      exact (div_nonneg zero_le_one (zero_le_one.trans α.property.1.le)).trans path.range.1
  exact ⟨H,h,fun _ hq hqa _ hr => h.real_conditional hq hqa hr hg⟩

end Group13.Back
#print axioms Group13.Back.Result.on_history
#print axioms Group13.Back.Result.real_conditional
#print axioms Group13.Back.backward_clock_real
