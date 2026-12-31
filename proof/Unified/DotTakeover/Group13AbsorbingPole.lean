import Unified.Local17.TimeChange
import Unified.Local20.WindowClock
import Unified.TailBasis
import Unified.ClockOne

/-! Endpoint pole on the actual spacetime clock. The finite-prefix result
uses only the coefficient clock. The change of variables includes infinite
clocks and uses the repository time change and affine measure identities. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
open Unified Unified.Tail SheTheorem

namespace Group13.Absorbing

section Endpoint
variable {Ω : Type*} {u : Paths.Field Ω} {α γ x : ℝ} {T U : ℝ≥0}

def pole (T : ℝ≥0) (x γ : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  heatKernel ((T:ℝ)-s) (x-y) * (u s ω y : ℝ)^γ

def poleCost (α : ℝ) (T : ℝ≥0) (x γ : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (heatKernel ((T:ℝ)-p.1) (x-p.2))) ^ α * Clock.power u (α*γ) ω p

def poleClock (α : ℝ) (U T : ℝ≥0) (x γ : ℝ) (u : Paths.Field Ω) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, poleCost α T x γ u ω p ∂Clock.spaceTime U

theorem pole_zero {s : ℝ≥0} (hs : T ≤ s) (ω : Ω) (y : ℝ) :
    pole T x γ u s ω y = 0 := by
  have h : ¬ 0 < (T:ℝ) - s := not_lt.mpr (sub_nonpos.mpr hs)
  simp [pole, heatKernel, h]

theorem pole_clock_eq (hα : 0 ≤ α) (hγ : 0 ≤ γ) (U T : ℝ≥0) (x : ℝ)
    (u : Paths.Field Ω) (ω : Ω) (hm : Measurable (poleCost α T x γ u ω)) :
    clock α 0 U (pole T x γ u) ω = poleClock α U T x γ u ω := by
  rw [poleClock, Clock.spaceTime, lintegral_prod _ hm.aemeasurable, clock, NNReal.coe_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := (U:ℝ)))] with s hs
  apply lintegral_congr
  intro y
  have hp := heatKernel_nonneg ((T:ℝ)-s) (x-y)
  have hu := (u s.toNNReal ω y).coe_nonneg
  simp only [pole, poleCost, Clock.power, Real.coe_toNNReal s hs.1.le]
  rw [Real.eNorm_eq_ofReal (mul_nonneg hp (Real.rpow_nonneg hu _)),
    ENNReal.ofReal_mul hp, ENNReal.mul_rpow_of_nonneg _ _ hα,
    ← ENNReal.ofReal_rpow_of_nonneg hu hγ, ENNReal.ofReal_coe_nnreal, ← ENNReal.rpow_mul,
    mul_comm γ α]

theorem poleClock_short (hα : 0 ≤ α) (h : U < T)
    (x γ : ℝ) (u : Paths.Field Ω) (ω : Ω)
    (hf : (∫⁻ p, Clock.power u (α*γ) ω p ∂Clock.spaceTime U) < ∞) :
    poleClock α U T x γ u ω < ∞ := by
  have h₀ : 0 < (T:ℝ)-U := sub_pos.mpr h
  let c := ENNReal.ofReal (heatKernel ((T:ℝ)-U) 0) ^ α
  have hc : c < ∞ := ENNReal.rpow_lt_top_of_nonneg hα ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hc hf)
  rw [← lintegral_const_mul' _ _ hc.ne]
  apply lintegral_mono_ae
  have hmem : ∀ᵐ p ∂Clock.spaceTime U, p.1 ∈ Ioc (0:ℝ) (U:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  apply mul_le_mul_left
  apply ENNReal.rpow_le_rpow _ hα
  apply ENNReal.ofReal_le_ofReal
  have hl : (T:ℝ)-U ≤ (T:ℝ)-p.1 := sub_le_sub_left hp.2 _
  have ht := h₀.trans_le hl
  refine (heatKernel_le_at_zero ht _).trans ?_
  simp only [heatKernel, ite_eq_left ht, ite_eq_left h₀, zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) h₀))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (by positivity)))

end Endpoint

section Scaling
open Unified.Local17.Zoom
open Unified.Local20.Window (coord coord_embedding affine_map time_map)
variable {Ω : Type*} {α γ k : ℝ} {T : ℝ≥0}

def poleFactor (T : ℝ≥0) (k γ : ℝ) := Real.sqrt T * ((T:ℝ)^(-k))^γ

/-- This identity also holds when s ≥ 1, since both kernels then vanish. -/
theorem pole_scale (hT : 0 < T) (k γ x : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (z : ℝ) :
    pole 1 0 γ (field T k x u) s w z =
      poleFactor T k γ * pole T x γ u (T*s) w (x+Real.sqrt T*z) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  rw [pole, pole, field_coe hT, Real.mul_rpow (Real.rpow_nonneg ht.le _) (NNReal.coe_nonneg _),
    NNReal.coe_one, NNReal.coe_mul, show (T:ℝ)-T*s = T*(1-(s:ℝ)) by ring, poleFactor]
  have he : heatKernel (1-(s:ℝ)) (0-z) =
      Real.sqrt T * heatKernel ((T:ℝ)*(1-s)) (x-(x+Real.sqrt T*z)) := by
    by_cases h : 0 < 1 - (s:ℝ)
    · rw [heatKernel, ite_eq_left h, heatKernel, ite_eq_left (mul_pos ht h),
        show 2 * Real.pi * ((T:ℝ)*(1-s)) = (T:ℝ)*(2 * Real.pi * (1-s)) by ring,
        Real.sqrt_mul ht.le, show -(x-(x+Real.sqrt T*z))^2 / (2*((T:ℝ)*(1-s))) =
          -(0-z)^2 / (2*(1-(s:ℝ))) by
            rw [show x-(x+Real.sqrt T*z) = Real.sqrt T*(0-z) by ring,
              mul_pow, Real.sq_sqrt ht.le]
            field_simp]
      rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · simp [heatKernel, h, mul_pos_iff_of_pos_left ht]
  rw [he]
  ring

theorem poleCost_scale (hT : 0 < T) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (k x : ℝ)
    (u : Paths.Field Ω) (w : Ω) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    poleCost α 1 0 γ (field T k x u) w p =
      ENNReal.ofReal ((poleFactor T k γ) ^ α) *
        poleCost α T x γ u w (coord T 0 x p) := by
  have h (d : ℝ≥0) (y : ℝ) (v : Paths.Field Ω) (r : ℝ × ℝ) (hr : 0 ≤ r.1) :
      poleCost α d y γ v w r = ENNReal.ofReal (pole d y γ v r.1.toNNReal w r.2 ^ α) := by
    have hu := (v r.1.toNNReal w r.2).coe_nonneg
    have hk := heatKernel_nonneg ((d:ℝ)-r.1) (y-r.2)
    simp only [poleCost, Clock.power, pole, Real.coe_toNNReal _ hr]
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hk (Real.rpow_nonneg hu _)) hα,
      ENNReal.ofReal_mul hk, ENNReal.mul_rpow_of_nonneg _ _ hα,
      ← ENNReal.ofReal_rpow_of_nonneg hu hγ, ENNReal.ofReal_coe_nnreal, ← ENNReal.rpow_mul,
      mul_comm γ α]
  have hm : 0 ≤ (coord T 0 x p).1 := by
    simp only [Unified.Local20.Window.coord,Prod.map,zero_add]
    exact mul_nonneg T.coe_nonneg hp
  have hc : 0 ≤ poleFactor T k γ := by unfold poleFactor; positivity
  have hz : 0 ≤ pole T x γ u (T*p.1.toNNReal) w (x+Real.sqrt T*p.2) :=
    mul_nonneg (heatKernel_nonneg _ _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  rw [h _ _ _ _ hp, h _ _ _ _ hm, pole_scale hT, Real.mul_rpow hc hz,
    ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
  simp only [Unified.Local20.Window.coord, Prod.map, zero_add, Real.toNNReal_mul T.coe_nonneg,
    Real.toNNReal_coe]

theorem poleClock_scale (hT : 0 < T) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (bal : k*(α-α*γ) = (3-α)/2) (x : ℝ) (u : Paths.Field Ω) (w : Ω) :
    poleClock α 1 1 0 γ (field T k x u) w =
      ENNReal.ofReal ((T:ℝ)^(-α*k)) * poleClock α T T x γ u w := by
  have ht := NNReal.coe_pos.mpr hT
  have hmap : (Clock.spaceTime 1).map (coord T 0 x) =
      ENNReal.ofReal ((T:ℝ)⁻¹ * (Real.sqrt T)⁻¹) • Clock.spaceTime T := by
    rw [Clock.spaceTime, Clock.spaceTime, NNReal.coe_one, Unified.Local20.Window.coord,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), time_map ht,
      affine_map (Real.sqrt_pos.mpr ht), Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity), zero_add]
  have hc : (poleFactor T k γ)^α * ((T:ℝ)⁻¹ * (Real.sqrt T)⁻¹) = (T:ℝ)^(-α*k) := by
    rw [poleFactor, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    linarith
  have hm : ∀ᵐ p ∂Clock.spaceTime 1, p.1 ∈ Ioc (0:ℝ) ((1:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have he : poleClock α 1 1 0 γ (field T k x u) w =
      ∫⁻ p, ENNReal.ofReal ((poleFactor T k γ)^α) *
        poleCost α T x γ u w (coord T 0 x p) ∂Clock.spaceTime 1 := by
    apply lintegral_congr_ae
    filter_upwards [hm] with p hp using poleCost_scale hT hα hγ k x u w p hp.1.le
  rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← (coord_embedding ht 0 x).lintegral_map (poleCost α T x γ u w),
    hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by unfold poleFactor; positivity) _), hc]
  rfl

theorem poleClock_finite_iff (hT : 0 < T) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (bal : k*(α-α*γ) = (3-α)/2) (x : ℝ) (u : Paths.Field Ω) (w : Ω) :
    poleClock α 1 1 0 γ (field T k x u) w ≠ ∞ ↔ poleClock α T T x γ u w ≠ ∞ := by
  rw [poleClock_scale hT hα hγ bal]
  constructor
  · exact fun h e => h (by rw [e, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _)).ne'])
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

end Scaling

end Group13.Absorbing

#check Group13.Absorbing.poleClock_scale
#print axioms Group13.Absorbing.pole_clock_eq
#print axioms Group13.Absorbing.poleClock_short
#print axioms Group13.Absorbing.pole_scale
#print axioms Group13.Absorbing.poleCost_scale
#print axioms Group13.Absorbing.poleClock_scale
#print axioms Group13.Absorbing.poleClock_finite_iff
