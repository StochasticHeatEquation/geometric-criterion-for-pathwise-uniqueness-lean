import Unified.Local18.RealUpper
import Unified.RegularEndpoint

/-!
A countable family of positive heat lags suffices. The growth in mass
must hold with the same constant across starts. A separate estimate
for each mass cutoff does not have these quantifiers.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped ENNReal NNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

/-- The heat trace on regular measures is Regular.heat_trace in HolderTrace. -/
def traceAtLags : Prop :=
  ∀ η : FM, η ∈ regularMeasures → ∀ x : ℝ,
    Tendsto (fun j => evolve η (lag j) x) atTop (𝓝 (readProfile η x : ℝ))

def smoothMoments (P : Measure FM) (M q β : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ x z : ℝ, ∀ j : ℕ, |x-z| ≤ 1 →
    (∫⁻ η, ENNReal.ofReal |evolve η (lag j) x - evolve η (lag j) z| ^ q ∂P) ≤
      (K * ENNReal.ofReal (M ^ q)) * ENNReal.ofReal |x-z| ^ β

variable {P : Measure FM} {M q β : ℝ} {L : ℝ≥0∞}

theorem regular_from_smooth (h : smoothMoments P M q β L)
    (hq : 0 < q) (hb : 1 < β) (hl : L < ∞) :
    ∀ᵐ η ∂P, η ∈ regularMeasures :=
  regular_of_grid_increments (Y := id) measurable_id hq hb
    (ENNReal.mul_ne_top hl.ne ENNReal.ofReal_ne_top) h

theorem raw_from_smooth (tr : traceAtLags) (h : smoothMoments P M q β L)
    (hq : 0 < q) (hb : 1 < β) (hl : L < ∞) (x z : ℝ) (hx : |x-z| ≤ 1) :
    (∫⁻ η, ENNReal.ofReal |(readProfile η x : ℝ) - readProfile η z| ^ q ∂P) ≤
      (L * ENNReal.ofReal (M ^ q)) * ENNReal.ofReal |x-z| ^ β := by
  let F (j : ℕ) (η : FM) := ENNReal.ofReal |evolve η (lag j) x - evolve η (lag j) z| ^ q
  have hm (j : ℕ) : Measurable (F j) := by
    have m (x : ℝ) := measurable_evolve (Y := @id FM) measurable_id (lag_mem j).1 x
    exact (continuous_abs.measurable.comp ((m x).sub (m z))).ennreal_ofReal.pow_const q
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) hm).trans ?_)
  · filter_upwards [regular_from_smooth h hq hb hl] with η hη
    have ht := ((tr η hη x).sub (tr η hη z)).abs
    exact (((ENNReal.continuous_ofReal.tendsto _).comp ht).ennrpow_const q).liminf_eq.ge
  exact liminf_le_of_frequently_le (Eventually.of_forall fun j => h x z j hx).frequently

theorem edge_from_smooth (tr : traceAtLags) (h : smoothMoments P M q β L)
    (hM : 0 < M) (hq : 0 < q) (hb : 1 < β) (hl : L < ∞) :
    edgeMoments P M q β L := by
  intro n i _
  let x := grid n i
  let z := grid n (i+1)
  have hd : |x-z| = (1/2 : ℝ)^n := by
    unfold x z grid
    rw [← sub_div, Int.cast_add, Int.cast_one, sub_add_cancel_left, abs_div,
      abs_neg, abs_one, abs_of_pos (by positivity), div_pow, one_pow]
  have b := raw_from_smooth tr h hq hb hl x z (by
    rw [hd]
    exact pow_le_one₀ (by norm_num) (by norm_num))
  have hp : 0 < M ^ q := by positivity
  have e (η : FM) : ENNReal.ofReal |diffAt η n i / M| ^ q =
      ENNReal.ofReal |diffAt η n i| ^ q * (ENNReal.ofReal (M ^ q))⁻¹ := by
    rw [abs_div, abs_of_pos hM, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      Real.div_rpow (abs_nonneg _) hM.le, ENNReal.ofReal_div_of_pos hp,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, div_eq_mul_inv]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')]
  refine (mul_le_mul_left b _).trans_eq ?_
  rw [hd, ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hb.le),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2),
    mul_right_comm L, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top, mul_one]

variable {Q : Kernel FM FM} {γ c D : ℝ}

/-- The bridge only requires one jointly measurable backward reading
at horizon one per start. Neither its continuity nor a common sample
space across initial measures is used. -/
def backwardAt.{u} (Q : Kernel FM FM) (μ : FM) (γ c D : ℝ) : Prop :=
  ∃ (Ω : Type u) (_m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Ω → FM) (G : Ω → ℝ → ℝ≥0),
    Measurable X ∧ P.map X = Q μ ∧ Measurable (Function.uncurry G) ∧
    (∀ᵐ w ∂P, (X w : Measure ℝ) = Paths.densityMeasure (G w)) ∧
    ∀ x, P.real {w | (G w x : ℝ) ≤ evolve μ 1 x / 2} ≤
      D * Real.exp (-c * evolve μ 1 x ^ (1 - γ))

theorem positive_from_smooth.{u} (tr : traceAtLags)
    (h : ∀ μ : FM, μ ≠ 0 → smoothMoments (Q μ) (massScale μ) q β L)
    (ord : positiveOrder Q) (back : ∀ μ, μ ≠ 0 → backwardAt.{u} Q μ γ c D)
    (hq : 0 < q) (hb : 1 < β) (hl : L < ∞) :
    PositiveInputs Q γ c D q β L := by
  have reg := fun μ hm => regular_from_smooth (h μ hm) hq hb hl
  refine ⟨reg, ord, fun μ hm => edge_from_smooth tr (h μ hm) (scale_pos μ) hq hb hl, ?_⟩
  intro μ hm
  obtain ⟨Ω, m, P, prob, X, G, mx, law, mg, rg, bd⟩ := back μ hm
  exact descent_from_reading mx law (reg μ hm) mg rg bd

end Unified.Local18
