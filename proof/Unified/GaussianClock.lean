import Unified.GaussianCutoff
import Unified.WalshClock

/-! Global Gaussian clock via stopping the Walsh integral at a deterministic band. -/
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
open Unified.Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ C : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem Solution.local_budget (h : Solution W γ μ X u) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power u (2*γ) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨_,hL,he⟩ := h.equation _ ht
  let H := integrand γ u (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand h.paths.predictable γ
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hb,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hb,?_⟩
  filter_upwards [ha,he,h.paths.initial] with ω haw hew hinit
  intro low
  have hγ : 0 ≤ γ := le_trans (by norm_num) h.admissible.1
  refine (energy_core hγ u h.paths.predictable ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew t).2.2.2

theorem Solution.clock (h : Solution W γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => h.local_budget hC L R T (hb R)
  refine finite_of_local_bounds T u (2*γ) h.paths.cadlag
    (ae_of_all _ fun ω => (measurable_power h.paths.predictable _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem Solution.global_clock (h : Solution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

end Unified.Gaussian
