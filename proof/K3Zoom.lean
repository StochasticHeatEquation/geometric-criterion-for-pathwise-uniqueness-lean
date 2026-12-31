import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SHEUnified.K3.Zoom

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {E : Set Ω}

/-- Past event E is kept throughout. X is the initial backward test, M the
stopped martingale increment. Nonnegative drift only enters via domination. -/
theorem stopped_event_fatou
    {X Y : Ω → ℝ} {Z M : ℕ → Ω → ℝ}
    (ix : Integrable X (Q.restrict E))
    (im : ∀ n, Integrable (M n) (Q.restrict E))
    (zero : ∀ n, (∫ ω in E, M n ω ∂Q) = 0)
    (mz : ∀ n, AEMeasurable (Z n) (Q.restrict E))
    (dom : ∀ n, ∀ᵐ ω ∂Q.restrict E, 0 ≤ Z n ω ∧ Z n ω ≤ X ω + M n ω)
    (conv : ∀ᵐ ω ∂Q.restrict E, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) :
    (∫⁻ ω in E, ENNReal.ofReal (Y ω) ∂Q) ≤ ENNReal.ofReal (∫ ω in E, X ω ∂Q) := by
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Z n ω)
  have bound (n : ℕ) :
      (∫⁻ ω in E, A n ω ∂Q) ≤ ENNReal.ofReal (∫ ω in E, X ω ∂Q) := by
    have nn : 0 ≤ᵐ[Q.restrict E] X + M n :=
      (dom n).mono fun _ h => h.1.trans h.2
    have eq := ofReal_integral_eq_lintegral_ofReal (ix.add (im n)) nn
    rw [integral_add' ix (im n),zero n,add_zero] at eq
    rw [eq]
    exact lintegral_mono_ae ((dom n).mono fun _ h => ENNReal.ofReal_le_ofReal h.2)
  refine le_trans ?_ ((lintegral_liminf_le' (μ:=Q.restrict E) (u:=atTop) (f:=A)
    (fun n => (mz n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall bound)))
  apply lintegral_mono_ae
  filter_upwards [conv] with ω hω
  exact (ENNReal.tendsto_ofReal hω).liminf_eq.symm.le

/-- No lower bound on the event mass is needed. The threshold R can be
chosen before E, since only the deterministic constant C occurs in C/R. -/
theorem past_event_tail {Y : Ω → ℝ} {C R τ mass : ℝ≥0∞}
    (my : AEMeasurable Y (Q.restrict E))
    (bound : (∫⁻ ω in E, ENNReal.ofReal (Y ω) ∂Q) ≤ C * mass)
    (r0 : R ≠ 0) (rf : R ≠ ∞) (large : C ≤ τ * R) :
    Q ({ω | R ≤ ENNReal.ofReal (Y ω)} ∩ E) ≤ τ * mass := by
  have h := meas_ge_le_lintegral_div my.ennreal_ofReal r0 rf
  refine le_trans ?_ (h.trans ?_)
  · exact le_of_eq (Measure.restrict_apply₀
      (nullMeasurableSet_le aemeasurable_const my.ennreal_ofReal)).symm
  · apply (ENNReal.div_le_iff r0 rf).mpr
    exact bound.trans ((mul_le_mul_of_nonneg_right large (show 0 ≤ mass from bot_le)).trans_eq (mul_right_comm τ R mass))

#check stopped_event_fatou
#check past_event_tail
#print axioms stopped_event_fatou
#print axioms past_event_tail
end SHEUnified.K3.Zoom
