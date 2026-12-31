import Unified.Local20.MixedClock
import Unified.Local20.NoiseMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
The absorption step of local-weighted-comparison-proof.tex (25b7dffd).
The same event estimate works for any smaller initial sigma-field.
The random fields are evaluated on the original Lebesgue slab.
-/

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} {m₀ m₁ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {a k B : ℝ} {b X R : Ω → Field} {Y : Ω → Hilbert}

def normAt (a : ℝ) (X : Ω → Field) (ω : Ω) := wNorm a (X ω)

/-- Sectionwise finite weighted Lᵃ norm, integrable over probability. -/
structure FiniteWeighted (P : Measure Ω) (a : ℝ) (X : Ω → Field) : Prop where
  meas : ∀ᵐ ω ∂P, Measurable (X ω)
  finite : ∀ᵐ ω ∂P, eLpNorm' (weight • X ω) a slab ≠ ∞
  integrable : Integrable (normAt a X) P

/-- b is nonnegative, with the same uniform bound on the full input strip. -/
structure Coefficient (P : Measure Ω) (B : ℝ) (b : Ω → Field) : Prop where
  meas : ∀ᵐ ω ∂P, Measurable (b ω)
  bound : ∀ᵐ ω ∂P, ∀ᵐ p ∂slab, b ω p ∈ Icc 0 B

def forcing (b X R : Ω → Field) (ω : Ω) : Field := b ω * X ω + R ω

/-- No sign assumption on the numerical version chosen for the noise
constant. The added one also gives a strictly positive comparison constant. -/
def noiseCost (k : ℝ) := 1 + |k|

def threshold (a k : ℝ) := (2 * noiseCost k * (1 + linearCost a))⁻¹

def errorCost (k : ℝ) := 2 * noiseCost k * rootCost

theorem noiseCost_pos (k : ℝ) : 0 < noiseCost k := by unfold noiseCost; positivity

theorem threshold_pos (a k : ℝ) : 0 < threshold a k := by
  have := noiseCost_pos k
  have := linearCost_nonneg a
  unfold threshold
  positivity

theorem errorCost_pos (k : ℝ) : 0 < errorCost k :=
  mul_pos (mul_pos (by norm_num) (noiseCost_pos _)) rootCost_pos

theorem threshold_le_half (a k : ℝ) :
    noiseCost k * (linearCost a * threshold a k) ≤ 1/2 := by
  have hc := noiseCost_pos k
  have hL := linearCost_nonneg a
  unfold threshold
  rw [← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith

theorem Moment.restrict {H : Ω → Field}
    (h : Moment P m₀ a k H Y) (hm : m₁ ≤ m₀) : Moment P m₁ a k H Y :=
  fun G hG => h G (hm _ hG)

private theorem cond_of_event [IsFiniteMeasure P] (hm : m₀ ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) {C : ℝ}
    (h : ∀ G : Set Ω, MeasurableSet[m₀] G →
      (∫ ω in G, f ω ∂P) ≤ C * ∫ ω in G, g ω ∂P) :
    ∀ᵐ ω ∂P, P[f | m₀] ω ≤ C * P[g | m₀] ω := by
  have h' : P[f | m₀] ≤ᵐ[P.trim hm] P[C • g | m₀] := by
    refine ae_le_of_forall_setIntegral_le
      (Integrable.trim hm integrable_condExp stronglyMeasurable_condExp)
      (Integrable.trim hm integrable_condExp stronglyMeasurable_condExp) ?_
    intro G hG _
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hG,
      ← setIntegral_trim hm stronglyMeasurable_condExp hG,
      setIntegral_condExp hm hf hG, setIntegral_condExp hm (hg.smul C) hG]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact h G hG
  filter_upwards [ae_of_ae_trim hm h', condExp_smul (μ := P) C g m₀] with ω hω he
  rw [he] at hω
  exact hω

/-- For a difference input X, apply the actual q=1 noise estimate to bX+R.
This form also controls different iterates before absorption. -/
theorem event_bound (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    (hb : Coefficient P B b) (hx : FiniteWeighted P 2 X) (hr : FiniteWeighted P a R)
    (hy : Integrable (fun ω => ‖Y ω‖) P) (hj : Moment P m₀ a k (forcing b X R) Y)
    {G : Set Ω} (hG : MeasurableSet[m₀] G) :
    (∫ ω in G, ‖Y ω‖ ∂P) ≤ noiseCost k *
      (linearCost a * B * (∫ ω in G, normAt 2 X ω ∂P) +
        rootCost * ∫ ω in G, normAt a R ω ∂P) := by
  let F := fun ω => linearCost a * B * normAt 2 X ω + rootCost * normAt a R ω
  have hl := linearCost_nonneg a
  have hk := rootCost_pos.le
  have hc := noiseCost_pos k
  have hi : Integrable F P :=
    (hx.integrable.const_mul (linearCost a * B)).add (hr.integrable.const_mul rootCost)
  have hn (ω) : 0 ≤ F ω := add_nonneg
    (mul_nonneg (mul_nonneg hl hB) (wNorm_nonneg _ _)) (mul_nonneg hk (wNorm_nonneg _ _))
  have he : ∀ᵐ ω ∂P, eLpNorm' (emission (forcing b X R ω)) a slab ≤ ENNReal.ofReal (F ω) := by
    filter_upwards [hb.meas, hb.bound, hx.meas, hx.finite, hr.meas, hr.finite]
      with ω hbm hbb hxm hxf hrm hrf
    exact clock_mixed_real ha ha' hB (b := b ω) (f := X ω) (R := R ω)
      (hbb.mono fun _ h => (abs_of_nonneg h.1).trans_le h.2) (hbm.mul hxm) hrm hxf hrf
  have heq : (∫ ω in G, F ω ∂P) = linearCost a * B * (∫ ω in G, normAt 2 X ω ∂P) +
      rootCost * ∫ ω in G, normAt a R ω ∂P := by
    unfold F
    rw [integral_add (hx.integrable.integrableOn.const_mul _)
      (hr.integrable.integrableOn.const_mul _), integral_const_mul, integral_const_mul]
  rw [← heq]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (integral_nonneg hn))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hy.integrableOn
    (ae_of_all _ fun _ => norm_nonneg _), ENNReal.ofReal_mul hc.le,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  simp only [ofReal_norm]
  exact (hj G hG).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal ((le_abs_self k).trans (le_add_of_nonneg_left zero_le_one)))
    (lintegral_mono_ae (ae_restrict_of_ae he)))

/-- Weighted linear contraction and remainder, on every initial event. -/
theorem half_bound (ha : 1 < a) (ha' : a ≤ 2)
    (hb : Coefficient P (threshold a k) b)
    (hx : FiniteWeighted P 2 X) (hr : FiniteWeighted P a R)
    (hy : Integrable (fun ω => ‖Y ω‖) P) (hj : Moment P m₀ a k (forcing b X R) Y)
    {G : Set Ω} (hG : MeasurableSet[m₀] G) :
    (∫ ω in G, ‖Y ω‖ ∂P) ≤
      (1/2) * (∫ ω in G, normAt 2 X ω ∂P) +
      noiseCost k * rootCost * ∫ ω in G, normAt a R ω ∂P := by
  apply (event_bound ha ha' (threshold_pos _ _).le hb hx hr hy hj hG).trans
  rw [mul_add, ← mul_assoc (noiseCost k) (linearCost a * threshold a k),
    ← mul_assoc (noiseCost k) rootCost]
  exact add_le_add (mul_le_mul_of_nonneg_right (threshold_le_half a k)
    (integral_nonneg fun _ => wNorm_nonneg _ _)) le_rfl

/-- After subtracting the two mild equations, Y represents wX.
This is the conditional norm inequality in local-weighted-comparison.tex. -/
theorem conditional_absorb [IsFiniteMeasure P] (hm : m₀ ≤ m) (ha : 1 < a) (ha' : a ≤ 2)
    (hb : Coefficient P (threshold a k) b)
    (hx : FiniteWeighted P 2 X) (hr : FiniteWeighted P a R)
    (hj : Moment P m₀ a k (forcing b X R) Y)
    (he : ∀ᵐ ω ∂P, Y ω =ᵐ[slab] weight • X ω) :
    ∀ᵐ ω ∂P, P[normAt 2 X | m₀] ω ≤ errorCost k * P[normAt a R | m₀] ω := by
  have hn : (fun ω => ‖Y ω‖) =ᵐ[P] normAt 2 X := by
    filter_upwards [he] with ω hw
    simpa only [toReal_eNorm, normAt, wNorm] using congrArg ENNReal.toReal (weighted_two_norm hw)
  have hy := hx.integrable.congr hn.symm
  refine cond_of_event hm hx.integrable hr.integrable fun G hG => ?_
  have hu := half_bound ha ha' hb hx hr hy hj hG
  rw [integral_congr_ae (ae_restrict_of_ae hn)] at hu
  unfold errorCost
  linarith

end Unified.Local20

#print axioms Unified.Local20.half_bound
#print axioms Unified.Local20.conditional_absorb
