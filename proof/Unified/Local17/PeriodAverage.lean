import Unified.Local17.PositiveResolventGrowth
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
Review 30. An independent half-line period argument for spectral-proof.tex
at 25b7dffd. All integration is on positive log-times, where the kernels
exist. Fubini integrability follows from the shift formula and a one-period
bound, without requiring integrability of the dominating weight globally.
-/

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {g : ℝ → ℝ} {T w B : ℝ}

theorem repeat_bound (ht : 0 < T) (per : ∀ t : ℝ, 0 ≤ t → g (t+T) = g t)
    (base : ∀ t ∈ Icc (0 : ℝ) T, g t ≤ B) (t : ℝ) (hp : 0 ≤ t) : g t ≤ B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  have upper := (div_lt_iff₀ ht).mp hn
  clear hn
  induction n generalizing t with
  | zero => simp only [Nat.cast_zero, zero_mul] at upper; exact (not_lt.mpr hp upper).elim
  | succ n ih =>
    rcases le_total t T with h|h
    · exact base t ⟨hp, h⟩
    rw [Nat.cast_succ, add_mul, one_mul] at upper
    rw [← sub_add_cancel t T, per _ (sub_nonneg.mpr h)]
    exact ih _ (sub_nonneg.mpr h) (by linarith)

theorem integral_period_shift (ht : 0 < T) (hw : 0 ≤ w)
    (per : ∀ t : ℝ, 0 ≤ t → g (t+T) = g t)
    (mg : Measurable g) (bound : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ B) :
    (∫ v in Ioc 0 T, g (v+w)) = ∫ v in Ioc 0 T, g v := by
  have int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    exact (integrableOn_const (C := B) (s := Ioc a b) (μ := volume)
      (by finiteness)).mono' mg.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun t h => bound t (ha.trans h.1.le))
  have he : (∫ v in T..w+T, g v) = ∫ v in (0 : ℝ)..w, g v := by
    have hs := intervalIntegral.integral_comp_add_right (a := 0) (b := w) g T
    rw [zero_add] at hs
    rw [← hs]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hw]
    exact fun v hv => per v hv.1
  have a := intervalIntegral.integral_add_adjacent_intervals
    (int 0 w le_rfl hw) (int w (w+T) hw (le_add_of_nonneg_right ht.le))
  have b := intervalIntegral.integral_add_adjacent_intervals
    (int 0 T le_rfl ht.le) (int T (w+T) ht.le (le_add_of_nonneg_left hw))
  rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm T w]
  linarith

variable {E : Type*} [MeasurableSpace E]

def average (T : ℝ) (G : ℝ → E → ℝ) (x : E) :=
  (∫ t in Ioc 0 T, G t x) / T

theorem average_measurable {G : ℝ → E → ℝ} (mg : Measurable (uncurry G)) :
    Measurable (average T G) :=
  (mg.stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (Ioc 0 T))).measurable.div_const T

theorem average_bounds {G : ℝ → E → ℝ} (ht : 0 < T) (mg : Measurable (uncurry G))
    (x : E) (bound : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G t x ∧ G t x ≤ B) :
    0 ≤ average T G x ∧ average T G x ≤ B := by
  have ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ G t x ∧ G t x ≤ B :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t h => bound t ⟨h.1.le, h.2⟩
  have ib : Integrable (fun _ => B) (volume.restrict (Ioc (0 : ℝ) T)) :=
    integrableOn_const (by finiteness)
  have hi : Integrable (fun t => G t x) (volume.restrict (Ioc 0 T)) :=
    ib.mono_nonneg (mg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae.mono fun _ h => h.1) (ae.mono fun _ h => h.2)
  unfold average
  refine ⟨div_nonneg (integral_nonneg_of_ae (ae.mono fun _ h => h.1)) ht.le, ?_⟩
  apply (div_le_iff₀ ht).mpr
  refine (integral_mono_ae hi ib (ae.mono fun _ h => h.2)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero, mul_comm]

/-- Integration of a log-time orbit with a kernel sending it to a scaled
translate. The integrals on individual slices are part of the hypotheses.
Their joint integrability is proved below. -/
theorem average_eigen {G : ℝ → E → ℝ} {K : Kernel E E} {a : ℝ}
    (ht : 0 < T) (hw : 0 ≤ w) (ha : 0 ≤ a) (mg : Measurable (uncurry G))
    (nn : ∀ t : ℝ, 0 ≤ t → ∀ x, 0 ≤ G t x)
    (x : E) [IsFiniteMeasure (K x)]
    (per : ∀ t : ℝ, 0 ≤ t → G (t + T) x = G t x)
    (base : ∀ t ∈ Icc (0 : ℝ) T, G t x ≤ B)
    (hi : ∀ t : ℝ, 0 ≤ t → Integrable (G t) (K x))
    (shift : ∀ t : ℝ, 0 ≤ t → act K (G t) x = a * G (t+w) x) :
    act K (average T G) x = a * average T G x := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  have bound := repeat_bound (g := fun t => G t x) ht per base
  have b (t : ℝ) (p : 0 ≤ t) : ‖G t x‖ ≤ B :=
    (Real.norm_of_nonneg (nn t p x)).le.trans (bound t p)
  have m : Measurable (fun t => G t x) :=
    mg.comp (measurable_id.prodMk measurable_const)
  have ae : ∀ᵐ t ∂μ, 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  have both : Integrable (uncurry G) (μ.prod (K x)) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr
      ⟨ae.mono fun t h => hi t h, ?_⟩
    have ic : Integrable (fun _ => a * B) μ := integrableOn_const (by finiteness)
    apply ic.mono' (mg.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    filter_upwards [ae] with t p
    change ‖∫ y, ‖G t y‖ ∂K x‖ ≤ a * B
    simp_rw [Real.norm_of_nonneg (nn t p _)]
    rw [Real.norm_of_nonneg (integral_nonneg (nn t p))]
    exact (shift t p).le.trans (mul_le_mul_of_nonneg_left (bound _ (add_nonneg p hw)) ha)
  unfold act average
  rw [integral_div, ← integral_integral_swap both]
  have e : (∫ t, ∫ y, G t y ∂K x ∂μ) = ∫ t, a * G (t+w) x ∂μ :=
    integral_congr_ae (ae.mono fun t p => shift t p)
  rw [e, integral_const_mul, mul_div_assoc, integral_period_shift ht hw per m b]

end Unified.Local17
