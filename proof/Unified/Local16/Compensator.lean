import Unified.Local16.Compensation
import Unified.Local16.Exhaust

/-! Predictable compensator identity on the full mark space, tested on every
predictable set up to the chosen terminal time. Both sides may be infinite. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

theorem tilted_compensator (t : ℝ≥0) {k : Ω × Point → ℝ} (hk : MarkedPredictable F k)
    (h01 : ∀ z, k z = 0 ∨ k z = 1) :
    (∫⁻ ω, ∫⁻ p in before t, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂c.law D hl hu hb t) =
      ∫⁻ ω, ∫⁻ p in before t, ENNReal.ofReal ((1 + c.field l u (ω,p)) * k (ω,p))
        ∂intensity a ∂c.law D hl hu hb t := by
  let Q := c.law D hl hu hb t
  let w := Test.slice a hk h01
  let x (n) := (w n).count D t
  let y (n) := (w n).charge (c.kernel l u) t
  have hx (n) : Integrable (x n) Q := c.tilted_count_integrable D hl hu hb (w n) t
  have hy (n) : Integrable (y n) Q := c.tilted_charge_integrable D hl hu hb (w n) t
  have hx' (n) (ω) : 0 ≤ x n ω := integral_nonneg fun p => (w n).nonneg (ω,p)
  have hy' (n) (ω) : 0 ≤ y n ω := integral_nonneg fun p =>
    mul_nonneg (Real.exp_pos _).le ((w n).nonneg (ω,p))
  have hxy (n) : (∫ ω, x n ω ∂Q) = ∫ ω, y n ω ∂Q := by
    simpa only [x,y,Q,Test.count,Test.charge,Test.weight,c.kernel_exp hb] using
      c.tilted_compensation D hl hu hb (w n) t
  have ex (n : ℕ) : ∀ᵐ ω ∂Q, (∫⁻ p in spanningSets (intensity a) n,
      ENNReal.ofReal (k (ω,p)) ∂(D.N ω).restrict (before t)) = ENNReal.ofReal (x n ω) := by
    apply (c.law_ae D hl hu hb t).mpr
    filter_upwards [D.version (w n).A] with ω hω
    have hf : D.N ω (w n).A.carrier ≠ ∞ := by rw [hω]; finiteness
    have hi := MarkedPRM.finite_section (w n).A (w n).pred (w n).bound (w n).supp ω hf
    have he := Test.slice_lintegral a hk h01 n ω ((D.N ω).restrict (before t)) (fun _ => 1)
    simp only [one_mul] at he
    exact he.trans (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ fun p => (w n).nonneg (ω,p))).symm
  have ey (n : ℕ) : ∀ᵐ ω ∂Q, (∫⁻ p in spanningSets (intensity a) n,
      ENNReal.ofReal ((1 + c.field l u (ω,p)) * k (ω,p)) ∂(intensity a).restrict (before t)) =
      ENNReal.ofReal (y n ω) := by
    refine ae_of_all Q fun ω => ?_
    have hi := section_int ((w n).weight_simple (c.kernel_pred l hu) (c.kernel_le hb)) ω
    have he := Test.slice_lintegral a hk h01 n ω ((intensity a).restrict (before t))
      (fun p => 1 + c.field l u (ω,p))
    refine he.trans ?_
    have hv := ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := before t))
      (ae_of_all _ fun p => mul_nonneg (Real.exp_pos _).le ((w n).nonneg (ω,p)))
    simpa only [y, w, Test.charge, Test.weight, c.kernel_exp hb] using hv.symm

  exact (exhaust_lintegral a Q (fun ω => (D.N ω).restrict (before t))
    (fun ω p => ENNReal.ofReal (k (ω,p))) x hx hx' ex).trans
    ((iSup_congr fun n => congrArg ENNReal.ofReal (hxy n)).trans
    (exhaust_lintegral a Q (fun _ => (intensity a).restrict (before t))
      (fun ω p => ENNReal.ofReal ((1 + c.field l u (ω,p)) * k (ω,p))) y hy hy' ey).symm)

end Unified.Local16.Control
