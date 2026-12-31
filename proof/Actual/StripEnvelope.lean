import Actual.StripAbsorb
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

def tailMass (T : ℕ) (μ : FiniteMeasure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ _ : 2 ≤ n,
    ∫⁻ p in outside r, Conditional.heat μ (p.1 + 1/(n:ℝ)) p.2 ∂box T

def envelope (T : ℕ) (μ : FiniteMeasure ℝ) (a γ : ℝ) (C z : ℝ≥0∞) :=
  z ^ expL a γ * bound T μ a γ C ^ expH a γ

theorem envelope_fin (T : ℕ) (μ : FiniteMeasure ℝ) (h : Admissible a γ) (C : ℝ≥0∞)
    {z : ℝ≥0∞} (hz : z ≠ ∞) : envelope T μ a γ C z ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (exponents h).1.le hz)
    (ENNReal.rpow_ne_top_of_nonneg (exponents h).2.1 (bound_fin T μ a γ C))

theorem tail_zero (μ : FiniteMeasure ℝ) (hT : 0 < T) :
    Tendsto (tailMass T μ) atTop (𝓝 0) := heat_tail μ (by exact_mod_cast hT)

theorem envelope_zero (μ : FiniteMeasure ℝ) (hT : 0 < T) (h : Admissible a γ) (C : ℝ≥0∞) :
    Tendsto (fun r => envelope T μ a γ C (tailMass T μ r)) atTop (𝓝 0) := by
  have hu := (ENNReal.continuous_rpow_const (y:=expL a γ)).continuousAt.tendsto.comp (tail_zero μ hT)
  have hh := ENNReal.Tendsto.mul_const hu (b:=bound T μ a γ C ^ expH a γ)
    (.inr (ENNReal.rpow_ne_top_of_nonneg (exponents h).2.1 (bound_fin T μ a γ C)))
  simpa only [envelope,Function.comp_def,ENNReal.zero_rpow_of_pos (exponents h).1,zero_mul] using hh

open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range
variable [F.IsRightContinuous] {C : ℝ≥0∞}

omit [F.IsRightContinuous] in
theorem tail_mass_le (T : ℕ) (hn : 2 ≤ k) (r : ℝ) :
    (∫⁻ ω, mass ((Clock.spaceTime T).restrict (outside r)) (V uₖ) ω ∂P) ≤ tailMass T μ r := by
  have hm := V_meas (stage_pred D L μ b hk h.range)
  unfold mass
  rw [lintegral_lintegral_swap hm.aemeasurable,
    lintegral_congr_ae (ae_restrict_of_ae (stage_mean D L μ b hk h T)),strip_box]
  exact le_iSup_of_le k (le_iSup_of_le hn le_rfl)

theorem strip_envelope (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C)
    (S : Set Plane) {z : ℝ≥0∞}
    (hz : (∫⁻ ω, mass ((Clock.spaceTime T).restrict S) (V uₖ) ω ∂P) ≤ z) :
    (∫⁻ ω, normP ((Clock.spaceTime T).restrict S) a (coef b γ k uₖ) ω ∂P) ≤ envelope T μ a γ C z :=
  (expectation_interp (Clock.spaceTime T) S b h k (stage_pred D L μ b hk h.range)).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hz (exponents h).1.le)
      (ENNReal.rpow_le_rpow (uniform_norm D L μ b hk h hT hn hc hs) (exponents h).2.1))

theorem full_envelope (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C) :
    (∫⁻ ω, normP (Clock.spaceTime T) a (coef b γ k uₖ) ω ∂P) ≤
    envelope T μ a γ C (startMass T μ) := by
  simpa only [Measure.restrict_univ] using strip_envelope D L μ b hk h hT hn hc hs univ
    (z:=startMass T μ) (by rw [Measure.restrict_univ,stage_mass D L μ b hk h hT hn])

def LocalBound (A : H T →L[ℝ] H T) (r : ℝ) (ε : ℝ≥0∞) :=
  (∀ x, ‖A x‖ₑ ≤ ‖x‖ₑ) ∧ ∀ t : ℝ≥0, t ≤ (T:ℝ≥0) → ∀ x, |x| ≤ r → ‖A (kernel T t x)‖ₑ ≤ ε

omit m in
include h in
theorem split_cost {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) {A : H T →L[ℝ] H T}
    (hA : LocalBound A r ε) (k : ℕ) (v : Paths.Field Ω) (ω : Ω) :
    costInt A b γ k v ω ^ (1/a) ≤
      radius T * normP ((Clock.spaceTime T).restrict (outside r)) a (coef b γ k v) ω +
      ε * normP (Clock.spaceTime T) a (coef b γ k v) ω := by
  have ha := zero_lt_one.trans h.lower
  have hn := (one_div_pos.mpr ha).le
  unfold costInt
  rw [← lintegral_add_compl _ (measurable_outside r)]
  refine (ENNReal.rpow_add_le_add_rpow _ _ hn ((div_le_one ha).mpr h.lower.le)).trans
    (add_le_add (cost_restrict A b h k v ω _ (measurable_outside r) (radius_fin T)
      (fun z _ _ _ => (hA.1 _).trans (radius_bd ..))) ?_)
  refine (cost_restrict A b h k v ω _ (measurable_outside r).compl he ?_).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) hn) _)
  intro z hz _ ht
  exact hA.2 _ (Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht)) _ (not_lt.mp hz)

theorem residual_noise (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C)
    {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) {A : H T →L[ℝ] H T} (hA : LocalBound A r ε) :
    (∫⁻ ω, ‖A (X T uₖ ω - deterministic T μ hk)‖ₑ ∂P) ≤
      momentK a C * (radius T * envelope T μ a γ C (tailMass T μ r) +
        ε * envelope T μ a γ C (startMass T μ)) := by
  have hm := coef_meas (stage_pred D L μ b hk h.range) b γ k
  have hn' : Measurable (normP ((Clock.spaceTime T).restrict (outside r)) a (coef b γ k uₖ)) :=
    (hm.pow_const a).lintegral_prod_right'.pow_const (1/a)
  refine (stage_moment D L μ b hk h A hc hs).trans (mul_le_mul_right
    ((lintegral_mono (split_cost b h he hA k uₖ)).trans ?_) _)
  rw [lintegral_add_left (hn'.const_mul (radius T)),lintegral_const_mul' _ _ (radius_fin T),
    lintegral_const_mul' _ _ he]
  exact add_le_add (mul_le_mul_right (strip_envelope D L μ b hk h hT hn hc hs _
      (tail_mass_le D L μ b hk h T hn r)) _) (mul_le_mul_right (full_envelope D L μ b hk h hT hn hc hs) _)
end SHEClosed.Actual.Tight
