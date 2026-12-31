import Unified.Local16.Predictable

/-!
The original compensated integral is a true martingale by the deterministic
energy budget at each horizon. This statement alone is insufficient for the
stochastic exponential. We separately control the signed logarithm and the
finite-variation term in that exponential.
-/
open MeasureTheory Set Filter Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem log_bounds {g : ℝ} (hg : |g| ≤ 1 / 2) :
    0 ≤ g - Real.log (1 + g) ∧ g - Real.log (1 + g) ≤ 2 * g ^ 2 ∧
    |Real.log (1 + g)| ≤ 2 * |g| := by
  have hl := (factor_bounds hg).1
  have hp : 0 < 1 + g := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hd := Real.one_sub_inv_le_log_of_pos hp
  have he : g - (1 - (1 + g)⁻¹) = g ^ 2 / (1 + g) := by field_simp; ring
  have hh : g - Real.log (1 + g) ≤ 2 * g ^ 2 := by
    refine (sub_le_sub_left hd g).trans (he.le.trans ((div_le_iff₀ hp).mpr ?_))
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg g)]
  refine ⟨by linarith, hh, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [neg_le_abs g, mul_le_mul_of_nonneg_left hg (abs_nonneg g),
      sq_abs g, abs_nonneg g]
  · linarith [le_abs_self g, abs_nonneg g]

theorem log_square {g : ℝ} (hg : |g| ≤ 1 / 2) :
    Real.log (1 + g) ^ 2 ≤ 4 * g ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (log_bounds hg).2.2 2
  rw [sq_abs, mul_pow, sq_abs] at h
  norm_num at h
  exact h

theorem correction_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hm : Measurable f) (hi : Integrable (fun p => f p ^ 2) μ)
    (hb : ∀ p, |f p| ≤ 1 / 2) :
    Integrable (fun p => f p - Real.log (1 + f p)) μ ∧
    (∫ p, f p - Real.log (1 + f p) ∂μ) ≤ 2 * ∫ p, f p ^ 2 ∂μ := by
  have hc := hi.const_mul (2 : ℝ)
  have hd : Integrable (fun p => f p - Real.log (1 + f p)) μ := by
    refine hc.mono' (hm.sub (hm.const_add 1).log).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (log_bounds (hb p)).1]
    exact (log_bounds (hb p)).2.1
  rw [← integral_const_mul]
  exact ⟨hd, integral_mono hd hc (fun p => (log_bounds (hb p)).2.1)⟩

namespace Control

variable {a : Index} (c : Control a) {l : ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)

def compensated := D.localized (c.predictable l hu) (c.localization hl hu P)

theorem compensated_eq {s t : ℝ≥0} (hst : s ≤ t) :
    c.compensated D hl hu s =ᵐ[P]
      D.process ((c.predictable l hu).stopped (isStoppingTime_const F t))
        (c.stopped_square hl hu (isStoppingTime_const F t) t (fun _ => le_rfl)).1 s := by
  filter_upwards [D.localized_agrees (c.predictable l hu) (c.localization hl hu P)
    (isStoppingTime_const F t)
    (c.stopped_square hl hu (isStoppingTime_const F t) t (fun _ => le_rfl)).1 s]
    with ω hw using hw (WithTop.coe_le_coe.mpr hst)

theorem compensated_martingale : Martingale (c.compensated D hl hu) F P := by
  refine ⟨D.localized_adapted _ _, ?_⟩
  intro s t hst
  exact (condExp_congr_ae (c.compensated_eq D hl hu (le_refl t))).trans
    (((D.process_martingale _ _).condExp_ae_eq hst).trans (c.compensated_eq D hl hu hst).symm)

theorem compensated_second (t : ℝ≥0) :
    (∫ ω, c.compensated D hl hu t ω ^ 2 ∂P) ≤ (t : ℝ) * c.cap l := by
  let h := (c.predictable l hu).stopped (isStoppingTime_const F t)
  have hs := c.stopped_square (P := P) hl hu (isStoppingTime_const F t) t (fun _ => le_rfl)
  have he := c.compensated_eq D hl hu (le_refl t)
  refine (integral_congr_ae (he.mono (fun _ hw => congrArg (· ^ 2) hw))).le.trans ?_
  rw [D.process_isometry h hs.1 t]
  exact (setIntegral_le_integral hs.1.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hs.2

def logField (l : ℝ) (u : Paths.Field Ω) (p : Ω × Point) :=
  Real.log (1 + c.field l u p)

theorem log_predictable (l : ℝ) (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (c.logField l u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := c.predictable l hu
  unfold MarkedPredictable at h
  exact (h.const_add 1).log

include hl hu in
theorem stopped_log (hb : ∀ p, |c.field l u p| ≤ 1 / 2)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) (hle : ∀ ω, τ ω ≤ T) :
    MemLp (stopped τ (c.logField l u)) 2 (P.prod (intensity a)) := by
  have hs := (c.stopped_square (P := P) hl hu hτ T hle).1
  refine (memLp_two_iff_integrable_sq
    ((c.log_predictable l hu).stopped hτ).measurable.aestronglyMeasurable).mpr ?_
  refine (hs.integrable_sq.const_mul (4 : ℝ)).mono'
    (((c.log_predictable l hu).stopped hτ).measurable.pow_const (2 : ℕ)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ untilSet τ
  · simp only [stopped, indicator_of_mem hp, logField]
    exact log_square (hb p)
  · simp [stopped, hp]

def logLocalization (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hb : ∀ p, |c.field l u p| ≤ 1 / 2) (P : Measure Ω) [IsProbabilityMeasure P] :
    Localization a P F (c.logField l u) where
  seq := (c.localization hl hu P).seq
  stop := (c.localization hl hu P).stop
  square n := c.stopped_log hl hu hb (isStoppingTime_const F n) n (fun _ => le_rfl)
  cover := (c.localization hl hu P).cover

end Control
end Unified.Local16
