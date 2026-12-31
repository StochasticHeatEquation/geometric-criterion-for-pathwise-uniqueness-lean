import Unified.Local18.ScaleBounds
import Unified.Local18.SmoothInput
import Unified.HolderMoments
import Unified.HolderStop
import Unified.RegularPerturb

/-!
Uniform source estimates at mass cap one, with a deterministic rescaling
for each initial measure. The constants are chosen before the measure,
the probability space, the solution, and the stopping rule.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open Unified.Shift Unified.Shift.Endpoint Unified.Regular Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def down (μ : FM) : ℝ≥0 := (1 + μ.mass)⁻¹

theorem down_le (μ : FM) : down μ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right zero_le)

theorem down_mass (μ : FM) : ((down μ • μ).mass : ℝ) ≤ ↑(1 : ℕ) := by
  simp only [FiniteMeasure.mass, smul_apply, smul_eq_mul, NNReal.coe_mul, down,
    NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, Nat.cast_one]
  rw [inv_mul_eq_div, div_le_one (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem undo_down (μ : FM) : massScale μ * (down μ : ℝ) = 1 := by
  rw [massScale, Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, down,
    NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, mul_inv_cancel₀ (by positivity)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {τ : ℕ → Ω → WithTop ℝ≥0}
    {μ : FM} {q H : ℝ} {K : ℝ≥0∞}

/-- Remove a sequence of stops at one fixed heat lag. -/
theorem unstop_increment (mx : Measurable (X 1))
    (ms : ∀ n, MeasurableSet {ω | (1 : WithTop ℝ≥0) ≤ τ n ω})
    (cover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (1 : WithTop ℝ≥0) ≤ τ n ω)
    (mom : ∀ n, EndpointMoments P (τ n) X 1 q H K)
    (x z : ℝ) (hx : |x-z| ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal |(evolve (X 1 ω) (lag k) x -
      evolve (X 1 ω) (lag k) z) / |x-z|^H| ^ q ∂P) ≤ K := by
  let f := fun ω => ENNReal.ofReal |(evolve (X 1 ω) (lag k) x -
      evolve (X 1 ω) (lag k) z) / |x-z|^H| ^ q
  let E (n : ℕ) := {ω | (1 : WithTop ℝ≥0) ≤ τ n ω}
  have mm := measurable_evolve mx (lag_mem k).1
  have mf : Measurable f :=
    (continuous_abs.measurable.comp (((mm x).sub (mm z)).div_const _)).ennreal_ofReal.pow_const q
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop)
    (fun n => mf.indicator (ms n))).trans ?_)
  · filter_upwards [cover] with ω hω
    have ht : Tendsto (fun n => (E n).indicator f ω) atTop (𝓝 (f ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn using (indicator_of_mem (show ω ∈ E n from hn) f).symm
    exact ht.liminf_eq.ge
  refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
  rw [lintegral_indicator (ms n)]
  exact (mom n).2 x z _ hx (lag_mem k)

/-- Restore the deterministic mass factor only after applying the
moment estimate at mass cap one. -/
theorem smooth_of_stopped (mx : Measurable (X 1)) (hq : 0 < q) (hh : 0 < H)
    (ms : ∀ n, MeasurableSet {ω | (1 : WithTop ℝ≥0) ≤ τ n ω})
    (cover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (1 : WithTop ℝ≥0) ≤ τ n ω)
    (mom : ∀ n, EndpointMoments P (τ n) (scaledX (down μ) X) 1 q H K) :
    smoothMoments (P.map (X 1)) (massScale μ) q (H*q) K := by
  intro x z k hx
  have mm := measurable_evolve (Y := @id FM) measurable_id (lag_mem k).1
  have mf : Measurable (fun η : FM =>
      ENNReal.ofReal |evolve η (lag k) x - evolve η (lag k) z| ^ q) :=
    (continuous_abs.measurable.comp ((mm x).sub (mm z))).ennreal_ofReal.pow_const q
  rw [lintegral_map mf mx]
  by_cases he : x = z
  · subst z
    simp [ENNReal.zero_rpow_of_pos hq]
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  let Y := scaledX (down μ) X
  let d (ω : Ω) := evolve (Y 1 ω) (lag k) x - evolve (Y 1 ω) (lag k) z
  have b : (∫⁻ ω, ENNReal.ofReal |d ω| ^ q ∂P) ≤ K * ENNReal.ofReal |x-z| ^ (H*q) := by
    rw [rescale d hp hq hh]
    exact mul_le_mul_left (unstop_increment (X := Y) ((measurable_scale (down μ)).comp mx)
      ms cover mom x z ⟨hp,hx⟩ k) _
  have hpM := scale_pos μ
  have eq (ω : Ω) : ENNReal.ofReal |evolve (X 1 ω) (lag k) x - evolve (X 1 ω) (lag k) z| ^ q =
      ENNReal.ofReal (massScale μ ^ q) * ENNReal.ofReal |d ω| ^ q := by
    rw [show evolve (X 1 ω) (lag k) x - evolve (X 1 ω) (lag k) z = massScale μ * d ω by
      unfold d Y scaledX
      rw [evolve_scale, evolve_scale, ← mul_sub, ← mul_assoc, undo_down, one_mul]]
    rw [abs_mul, abs_of_pos hpM, ENNReal.ofReal_mul hpM.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg hpM.le hq.le]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_right b _).trans_eq (by rw [← mul_assoc, mul_comm _ K])

theorem grid_uniform.{v} {a j q H : ℝ} {C : ℝ≥0∞}
    (ha : 1 < a) (ha2 : a ≤ 2) (hj : 1 ≤ j) (hj2 : j ≤ 2)
    (hjq : j < q) (hh : 0 < H) (hh' : H < min 1 ((3-a)/a)) (hc : C < ∞) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (μ : FM) {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {X : Paths.Process Ω} {u : Paths.Field Ω},
      RandomPaths P F a (fun _ => μ) X u → Fixed X P →
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞) →
      (∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime F τ →
        ValueBound P τ (fun _ => μ) X u 1 a j q C ∧
        IncrementBound P τ (fun _ => μ) X u 1 a j q H C) →
      smoothMoments (P.map (X 1)) (massScale μ) q (H*q) K := by
  obtain ⟨K, hk, uniform⟩ := uniform_moments (D := 1) zero_lt_one ha ha2 hj hj2 hjq hh hh' hc 1
  refine ⟨K, hk, ?_⟩
  intro μ Ω m P inst F ic ir X u h hf clock est
  have hj0 := zero_le_one.trans hj
  have s := paths_scale (down μ) h
  have sc := scale_clock (down_le μ) hj0 clock
  obtain ⟨τ, ht, _, fin, cov⟩ := event_stops s.predictable s.initial_measurable hj0 sc
    (B := univ) MeasurableSet.univ (by simp) 1
  rw [cond_univ] at fin cov
  refine smooth_of_stopped ((h.adapted 1).mono (F.le _) le_rfl) (hj0.trans_lt hjq) hh
    (τ := τ) (fun n => F.le 1 _ ((ht n).measurableSet_ge 1)) cov ?_
  intro n
  obtain ⟨hv, hi⟩ := est (τ n) (ht n)
  exact uniform s (fixed_scale _ hf) Measure.AbsolutelyContinuous.rfl
    (ae_of_all _ fun _ => down_mass μ) (fin n) (ht n)
    (scale_valueBound (down_le μ) hj0 hjq.le hv) (scale_incrementBound (down_le μ) hj0 hjq.le hi)

end Unified.Local18
