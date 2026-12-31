import Actual.StripBound
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range
variable [F.IsRightContinuous] {C : ℝ≥0∞}

include h in
theorem finite_coef (T : ℕ) (v : Paths.Field Ω) :
    (∫⁻ ω, normP (Clock.spaceTime T) a (coef b γ k v) ω ∂P) ≠ ∞ := by
  have ha := zero_lt_one.trans h.lower
  let B := ENNReal.ofReal ((k:ℝ)^γ)
  let S : Set Plane := univ ×ˢ Icc (-(k:ℝ)) k
  have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hf : Clock.spaceTime T S ≠ ∞ := by
    unfold S
    rw [Clock.spaceTime,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Icc,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hb : B ≠ ∞ := ENNReal.ofReal_ne_top
  apply ne_of_lt
  refine lt_of_le_of_lt (b:= (B^a * Clock.spaceTime T S)^(1/a)) ?_
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha.le hb) hf)).lt_top
  refine (lintegral_mono (g:=fun _ => (B^a * Clock.spaceTime T S)^(1/a)) ?_).trans (by simp)
  intro ω
  apply ENNReal.rpow_le_rpow _ (by positivity : 0 ≤ 1/a)
  rw [← lintegral_indicator_const hs _]
  apply lintegral_mono
  intro z
  by_cases hy : |z.2| ≤ (k:ℝ)
  · rw [indicator_of_mem (show z ∈ S from ⟨mem_univ _,abs_le.mp hy⟩)]
    apply ENNReal.rpow_le_rpow _ ha.le
    have hw := ENNReal.ofReal_le_ofReal (mark_bound (k:=k) b h.pos.le h.sub.le z.2 (v z.1.toNNReal ω z.2))
    rwa [ENNReal.ofReal_toReal (coef_fin _ _ _ _ _)] at hw
  · simp [coef,Conditional.coefficient,hy,ENNReal.zero_rpow_of_pos ha]

theorem stage_norm (T : ℕ) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V uₖ) ω ∂P) ≤ radius T * μ.toMeasure univ +
      momentK a C * radius T * (∫⁻ ω, normP (Clock.spaceTime T) a (coef b γ k uₖ) ω ∂P) := by
  rw [← lintegral_congr_ae (normP_eq T (stage_pred D L μ b hk h.range)
    (stage_rep D L μ b hk h.range))]
  let d := deterministic T μ hk
  let R := radius T * μ.toMeasure univ
  have h1 (ω : Ω) : ‖X T uₖ ω‖ₑ ≤ R + ‖X T uₖ ω - d‖ₑ :=
    (by simpa only [add_sub_cancel] using eNorm_add_le d (X T uₖ ω - d) :
      ‖X T uₖ ω‖ₑ ≤ ‖d‖ₑ + ‖X T uₖ ω - d‖ₑ).trans (add_le_add_left (deterministic_bound T μ hk) _)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,mul_assoc]
  refine add_le_add le_rfl ((stage_moment D L μ b hk h (ContinuousLinearMap.id ℝ (H T)) hc hs).trans
    (mul_le_mul_right ?_ _))
  rw [← lintegral_const_mul' _ _ (radius_fin T)]
  exact lintegral_mono (cost_id T b h k uₖ)

def startMass (T : ℕ) (μ : FiniteMeasure ℝ) := ENNReal.ofReal T * μ.toMeasure univ

theorem startMass_fin (T : ℕ) (μ : FiniteMeasure ℝ) : startMass T μ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

omit [F.IsRightContinuous] in
theorem stage_mass (hT : 0 < T) (hn : 2 ≤ k) :
    (∫⁻ ω, mass (Clock.spaceTime T) (V uₖ) ω ∂P) = startMass T μ := by
  have hm := V_meas (stage_pred D L μ b hk h.range)
  unfold mass
  rw [lintegral_lintegral_swap hm.aemeasurable,
    lintegral_congr_ae (stage_mean D L μ b hk h T),strip_box]
  exact heat_mass μ (by exact_mod_cast hT) hn

def bound (T : ℕ) (μ : FiniteMeasure ℝ) (a γ : ℝ) (C : ℝ≥0∞) :=
  ENNReal.ofReal (Weighted.absorbC (expH a γ) (radius T * μ.toMeasure univ).toReal
    (momentK a C * radius T * startMass T μ ^ expL a γ).toReal) * (1+1:ℝ≥0∞)

theorem bound_fin (T : ℕ) (μ : FiniteMeasure ℝ) (a γ : ℝ) (C : ℝ≥0∞) :
    bound T μ a γ C ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)

theorem uniform_norm (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V uₖ) ω ∂P) ≤ bound T μ a γ C := by
  have h₁ := stage_norm D L μ b hk h T hc hs
  have hd := ENNReal.mul_ne_top (radius_fin T) (measure_ne_top μ.toMeasure univ)
  have hr := ENNReal.mul_ne_top (momentK_fin a hc) (radius_fin T)
  have hf := h₁.trans_lt (ENNReal.add_lt_top.mpr ⟨hd.lt_top,
    (ENNReal.mul_ne_top hr (finite_coef (P:=P) b h T uₖ)).lt_top⟩)
  obtain ⟨hl,hh,_,hh'⟩ := exponents h
  have he := ENNReal.mul_ne_top hr (ENNReal.rpow_ne_top_of_nonneg hl.le (startMass_fin T μ))
  have hi := expectation_interp (P:=P) (Clock.spaceTime T) univ b h k (stage_pred D L μ b hk h.range)
  rw [Measure.restrict_univ,stage_mass D L μ b hk h hT hn] at hi
  have ht := h₁.trans (add_le_add le_rfl (mul_le_mul_right hi _))
  rw [← mul_assoc (momentK a C * radius T)] at ht
  rcases hh.eq_or_lt with hh|hh
  · rw [← hh,ENNReal.rpow_zero,mul_one] at ht
    have h₀ := ENNReal.ofReal_le_ofReal (show (radius T * μ.toMeasure univ).toReal +
        (momentK a C * radius T * startMass T μ ^ expL a γ).toReal ≤
        Weighted.absorbC 0 (radius T * μ.toMeasure univ).toReal
          (momentK a C * radius T * startMass T μ ^ expL a γ).toReal by
      simp only [Weighted.absorbC,sub_zero,div_one,Real.rpow_one]
      linarith [ENNReal.toReal_nonneg (a:=radius T * μ.toMeasure univ),
        ENNReal.toReal_nonneg (a:=momentK a C * radius T * startMass T μ ^ expL a γ)])
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hd,ENNReal.ofReal_toReal he] at h₀
    unfold bound
    rw [← hh]
    exact (ht.trans h₀).trans (le_mul_of_one_le_right zero_le (le_add_self))
  · apply Weighted.absorb_en hf.ne hd he ENNReal.one_ne_top hh hh'
    rwa [mul_one]

end SHEClosed.Actual.Tight
