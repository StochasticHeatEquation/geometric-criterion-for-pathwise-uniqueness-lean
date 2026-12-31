import Unified.Local18.Descent
import Unified.Local18.Terminal
import Unified.Local18.Weight
import Unified.Local18.Survival

/-!
Fixed-time upper estimate for the unit hit integral. Take E = detects 0 1
and v to be a measurable reading of the continuous terminal profile.
At 24c8b2aa this is precisely the upper clause of HitLaw.hitEstimates
with the integral of NormalizedHit.unitHit. The geometric package is
separate from this Lake root. This file does not assert a solution law,
the stochastic inputs below, or the lower hit estimate on boxes.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

/-- Only terminal order is needed. No requirement on a joint filtration
or a survival estimate for the difference is imposed here. -/
def terminalOrder (Q : Kernel FM FM) : Prop :=
  ∀ μ ν : FM, ∃ P : Measure (FM × FM), IsProbabilityMeasure P ∧
    P.map Prod.fst = Q (μ + ν) ∧ P.map Prod.snd = Q μ ∧
    ∀ᵐ z ∂P, (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)

/-- All estimates are for the single horizon 1, including the absorbing
start. Constants, exponent and detector are common to all starts.
Descent is only required for Lebesgue-a.e. x, separately for each μ. -/
structure UnitInputs (Q : Kernel FM FM) (E : Set FM) (v : FM → ℝ → ℝ≥0)
    (γ ζ c B D : ℝ) : Prop where
  hitMeas : MeasurableSet E
  profileMeas : Measurable (fun p : FM × ℝ => (v p.1 p.2 : ℝ))
  fixed : ∀ μ, ∀ᵐ η ∂Q μ, readsUnit E v η
  order : terminalOrder Q
  holder : ∀ μ, ∃ J : FM → ℝ, Integrable J (Q μ) ∧
    (∫ η, J η ∂Q μ) ≤ B * (1 + (μ : Measure ℝ).real univ) ∧
    ∀ᵐ η ∂Q μ, modulusBound ζ (J η) (fun x => v η x)
  descent : ∀ μ, ∀ᵐ x ∂spatial,
    (Q μ).real {η | (v η x : ℝ) < HeatStart.evolve μ 1 x / 2} ≤
      D * Real.exp (-c * HeatStart.evolve μ 1 x ^ (1 - γ))

variable {Q : Kernel FM FM} {E : Set FM} {v : FM → ℝ → ℝ≥0} {γ ζ c A B D : ℝ}

def localMass (Q : Kernel FM FM) (A : ℝ) : Prop :=
  ∀ μ, (Q μ).real {η | 0 < (η : Measure ℝ) (Icc (-2) 2)} ≤ A * moment μ 4

theorem unit_small [IsMarkovKernel Q] (h : UnitInputs Q E v γ ζ c B D)
    (hs : localMass Q A) (μ : FM) :
    (Q μ).real E ≤ A * moment μ 4 := by
  refine le_trans ?_ (hs μ)
  exact ENNReal.toReal_mono (measure_ne_top (Q μ) _)
    (measure_mono_ae ((h.fixed μ).mono fun _ r => positive_mass_of_hit r))

theorem unit_zero [IsMarkovKernel Q] (h : UnitInputs Q E v γ ζ c B D)
    (hs : localMass Q A) :
    (Q 0).real E = 0 := by
  exact le_antisymm (by simpa [moment] using unit_small h hs 0) measureReal_nonneg

def holderConstant (B : ℝ) : ℝ := B * (1 + 1 / heatKernel 128 0)

theorem retained_cost (μ : FM) (hb : 0 ≤ B) (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32) :
    B * (1 + (retained μ : Measure ℝ).real univ) ≤
      holderConstant B * (1 + moment μ 1) ^ 36 := by
  rw [holderConstant, mul_assoc, add_mul, one_mul, one_div, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (one_le_pow₀ (le_add_of_nonneg_right (moment_nonneg μ 1)))
      (retained_mass μ hy)) hb

/-- Lift the one-time marginal bounds to the ordered pair. The two profiles
need not be sampled from the same driving noise. -/
theorem unit_large (h : UnitInputs Q E v γ ζ c B D)
    (hg : γ < 1) (hz : 0 < ζ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ L : ℝ, 24 ≤ L ∧ ∀ μ, L ≤ moment μ 1 → moment μ 128 ≤ (1 + moment μ 1) ^ 32 →
      (Q μ).real E ≤ (holderConstant B + 4 * D) / (1 + moment μ 1) ^ 10 := by
  obtain ⟨L, hl, bound⟩ := zero_decay.{0} hc (sub_pos.mpr hg) hz
  refine ⟨max L threshold, (show (24 : ℝ) ≤ L by linarith).trans (le_max_left _ _), ?_⟩
  intro μ hZ hY
  obtain ⟨hL, ht⟩ := max_le_iff.mp hZ
  obtain ⟨P, prob, big, small, ord⟩ := h.order (retained μ) (discarded μ)
  let : IsProbabilityMeasure P := prob
  rw [retained_add_discarded] at big
  obtain ⟨J, ij, cost, hm⟩ := h.holder (retained μ)
  have r := h.fixed μ
  have s := h.fixed (retained μ)
  have low := h.descent (retained μ)
  rw [← big] at r
  rw [← small] at s ij cost hm low
  rw [integral_map measurable_snd.aemeasurable ij.aestronglyMeasurable] at cost
  rw [← big, map_measureReal_apply measurable_fst h.hitMeas]
  let f (z : FM × FM) (x : ℝ) := (v z.2 x : ℝ)
  have mf : Measurable (Function.uncurry f) :=
    h.profileMeas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine bound _ hL P (J := J ∘ Prod.snd) (W := HeatStart.evolve (retained μ) 1)
    hd (measurable_fst h.hitMeas) mf (ij.comp_aemeasurable measurable_snd.aemeasurable)
    (cost.trans (retained_cost μ hb hY)) (ae_of_ae_map measurable_snd.aemeasurable hm)
    ?_ (fun _ hx => retained_heat μ ht hY hx) ?_
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable r,
      ae_of_ae_map measurable_snd.aemeasurable s, ord] with z rz sz oz
    exact ordered_zero rz sz oz
  filter_upwards [low] with x hx
  have m : Measurable (fun η => (v η x : ℝ)) :=
    h.profileMeas.comp (measurable_id.prodMk measurable_const)
  rw [map_measureReal_apply measurable_snd (measurableSet_lt m measurable_const)] at hx
  exact hx

/-- Specializing E to the detector of the interval (-1,1) makes the left
side definitionally unitHit K μ and the weight definitionally wide 128 μ.
The upper constant is chosen before μ. -/
theorem unitHit_upper (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    (h : UnitInputs (K 1) E v γ ζ c B D) (hs : localMass (K 1) A)
    (hg : γ < 1) (hz : 0 < ζ) (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, E.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  obtain ⟨L, hl, ht⟩ := unit_large h hg hz hc hb hd
  have pp := heatKernel_pos (by norm_num : (0 : ℝ) < 128) 0
  have hp : 0 ≤ holderConstant B + 4 * D := by unfold holderConstant; positivity
  obtain ⟨C, pC, est⟩ := upper_of_ranges (fun μ => (K 1 μ).real E) ha hp hl
    (fun _ => measureReal_le_one) (unit_small h hs) ht
  refine ⟨C, pC, fun μ => ?_⟩
  exact (integral_indicator_one (μ := K 1 μ) h.hitMeas).trans_le (est μ)

/-- The same uniform estimate from interval survival at t = 1, with no
independent p₄ survival bound for the full solution or its difference. -/
theorem unitHit_upper_of_intervals (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    (h : UnitInputs (K 1) E v γ ζ c B D) {R : ℝ}
    (surv : unitIntervalSurvival (K 1) A R) (ha : 0 ≤ A) (hr : 0 < R)
    (hg : γ < 1) (hz : 0 < ζ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, E.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  obtain ⟨N, hn, hs⟩ := local_survival ha hr surv
  exact unitHit_upper K h (A := N) hs hg hz hc hn hb hd

end Unified.Local18
