import Unified.Local16.SignedLimit
import Unified.Local16.Original

/-!
The likelihood in the candidate short-spatial-control-proof, jump case.
All martingale and conditional normalisation assertions refer to the original
filtration and the original Poisson law.
-/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
  {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]

theorem of_localization [F.IsComplete P] (D : MarkedPRM a P F) {g : Ω × Point → ℝ}
    (h : MarkedPredictable F g) (L : Localization a P F g) :
    Compensated D g (D.integral L.cost_finite h) := by
  refine ⟨g,0,(add_zero _).symm,h,measurable_const,?_,L,_,ae_of_all _
    (D.integral_cadlag L.cost_finite h),(D.integral_spec L.cost_finite h).localized_eq h L,?_⟩
  · intro t
    exact ae_of_all _ fun _ => by simp
  · exact ae_of_all _ fun _ _ => by simp [MarkedPRM.value, raw]

namespace Control

variable (c : Control a) {l : ℝ} {u : Paths.Field Ω}

theorem horizon (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun p => c.field l u (ω,p) ^ 2) (before t) (intensity a) ∧
    (∫ p in before t, c.field l u (ω,p) ^ 2 ∂intensity a) ≤ (t : ℝ) * c.cap l := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => t
  have he := c.stopped_energy hl hu (isStoppingTime_const F t) t ω le_rfl
  have hh : (before t).indicator (fun p => c.field l u (ω,p) ^ 2) =ᵐ[intensity a]
      fun p => stopped τ (c.field l u) (ω,p) ^ 2 := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hp' := pos_of_ne_zero hp
    by_cases hs : p.1 ≤ t
    · have hm : (ω,p) ∈ untilSet τ := ⟨hp', WithTop.coe_le_coe.mpr hs⟩
      rw [indicator_of_mem (show p ∈ before t from hs), stopped, indicator_of_mem hm]
    · have hm : (ω,p) ∉ untilSet τ := fun h => hs (WithTop.coe_le_coe.mp h.2)
      rw [indicator_of_notMem (show p ∉ before t from hs), stopped, indicator_of_notMem hm]
      norm_num
  refine ⟨(integrable_indicator_iff (before_meas t)).mp (he.1.congr hh.symm), ?_⟩
  rw [← integral_indicator (before_meas t), integral_congr_ae hh]
  exact he.2

def kernel (l : ℝ) (u : Paths.Field Ω) (z : Ω × Point) := -c.logField l u z

theorem kernel_pred (l : ℝ) (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (c.kernel l u) := Measurable.neg (c.log_predictable l hu)

omit m in
theorem kernel_le (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (z : Ω × Point) :
    |c.kernel l u z| ≤ 1 := by
  rw [kernel, abs_neg, logField]
  linarith [(log_bounds (hb z)).2.2, hb z]

omit m in
theorem kernel_exp (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (z : Ω × Point) :
    Real.exp (-c.kernel l u z) = 1 + c.field l u z := by
  rw [kernel, neg_neg, logField, Real.exp_log]
  linarith [(factor_bounds (hb z)).1]

omit m in
theorem kernel_psi (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (z : Ω × Point) :
    psi (c.kernel l u z) = c.field l u z - c.logField l u z := by
  rw [psi, c.kernel_exp hb, kernel]
  ring

omit m in
theorem kernel_jump (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (z : Ω × Point) :
    jump (c.kernel l u z) ^ 2 = c.field l u z ^ 2 := by
  rw [jump, c.kernel_exp hb]
  ring

theorem budget (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (t : ℝ≥0) (ω : Ω) :
    Signed.Budget a (c.kernel l u) t ω ((t : ℝ) * c.cap l) := by
  have he := c.horizon hl hu t ω
  have hm : Measurable (fun p => c.field l u (ω,p)) :=
    (c.predictable l hu).measurable.comp (measurable_prodMk_left (x := ω))
  constructor
  · simp_rw [c.kernel_psi hb]
    exact (correction_integral hm he.1 (fun p => hb (ω,p))).1
  · simp_rw [c.kernel_jump hb]
    exact he.1
  · simp_rw [c.kernel_jump hb]
    exact he.2

def kernelLocalization (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (P : Measure Ω) [IsProbabilityMeasure P] :
    Localization a P F (c.kernel l u) where
  seq := (c.logLocalization hl hu hb P).seq
  stop := (c.logLocalization hl hu hb P).stop
  cover := (c.logLocalization hl hu hb P).cover
  square n := by
    let τ := (c.logLocalization hl hu hb P).seq n
    have he : stopped τ (c.kernel l u) = -stopped τ (c.logField l u) := by
      funext z
      by_cases hz : z ∈ untilSet τ <;> simp [stopped, hz, kernel]
    rw [he]
    exact ((c.logLocalization hl hu hb P).square n).neg

variable [F.IsComplete P] (D : MarkedPRM a P F) (hl : 0 < l)
  (hu : Paths.PredictableField F.predictable u) (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

def logIntegral := D.integral (c.kernelLocalization hl hu hb P).cost_finite (c.kernel_pred l hu)

def likelihood := Laplace.density a (c.kernel l u) (c.logIntegral D hl hu hb)

theorem likelihood_eq (t : ℝ≥0) (ω : Ω) :
    c.likelihood D hl hu hb t ω =
      Real.exp (-c.logIntegral D hl hu hb t ω - ∫ p in before t,
        c.field l u (ω,p) - Real.log (1 + c.field l u (ω,p)) ∂intensity a) := by
  simp only [likelihood, Laplace.density, area, c.kernel_psi hb, logField]

theorem likelihood_pos (t : ℝ≥0) (ω : Ω) : 0 < c.likelihood D hl hu hb t ω :=
  Real.exp_pos _

theorem logIntegral_spec : Compensated D (c.kernel l u) (c.logIntegral D hl hu hb) :=
  of_localization D (c.kernel_pred l hu) (c.kernelLocalization hl hu hb P)

theorem likelihood_martingale : Martingale (c.likelihood D hl hu hb) F P :=
  Signed.martingale (c.logIntegral_spec D hl hu hb) (c.kernel_le hb)
    (fun t => ⟨_,ae_of_all _ (c.budget hl hu hb t)⟩)

theorem likelihood_initial (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    (∫ ω in E, c.likelihood D hl hu hb t ω ∂P) = P.real E :=
  Signed.initial (c.logIntegral_spec D hl hu hb) (c.kernel_le hb)
    (ae_of_all _ (c.budget hl hu hb t)) hE

theorem likelihood_mean (t : ℝ≥0) : (∫ ω, c.likelihood D hl hu hb t ω ∂P) = 1 := by
  simpa using c.likelihood_initial D hl hu hb t MeasurableSet.univ

end Control
end Unified.Local16
