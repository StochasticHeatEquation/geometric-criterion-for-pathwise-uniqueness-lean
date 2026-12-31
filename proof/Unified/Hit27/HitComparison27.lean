import Unified.Hit27.HitActual27

/- Only the small-start, compact-support part of the short-Laplace proof
   is needed if the exterior is estimated on an actual ordered pair. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ : ℝ} {D : ClockRoot.Driver P F a}
    {B : Local16.Strong.Fixed a} {X : Paths.Process Ω} {Q : ℝ≥0 → Terminal}
    {f : ℝ → ℝ} {L v : ℝ}

theorem payoff_lipschitz (hf : Test f L) {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure) :
    payoff f μ - payoff f ν ≤ obs f ν - obs f μ := by
  have hd : 0 ≤ obs f ν - obs f μ :=
    sub_nonneg.mpr (integral_mono_measure h (ae_of_all _ hf.nonneg) (hf.int ν))
  have he : payoff f ν = payoff f μ * exp (-(obs f ν - obs f μ)) := by
    unfold payoff
    rw [← exp_add]
    congr 1
    ring
  rw [he,← mul_one_sub]
  have hk : 1 - exp (-(obs f ν - obs f μ)) ≤ obs f ν - obs f μ := by
    linarith [Real.add_one_le_exp (-(obs f ν - obs f μ))]
  exact (mul_le_mul_of_nonneg_left hk (show 0 ≤ payoff f μ from (exp_pos _).le)).trans
    (mul_le_of_le_one_left hd (hf.payoff_le μ))

def ExteriorComparison (T : Terminal) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ μ ν : State, delta T f μ ν ≤ ∫ y, smooth v f y ∂ν.toMeasure

theorem actual_comparison [F.IsComplete P] [F.IsRightContinuous]
    (h : Actual D B γ X Q) (hf : Test f L) {t : ℝ≥0} (ht : 0 < t) :
    ExteriorComparison (Q t) f t := by
  obtain ⟨U,hu,hl,ho⟩ := h.ordered
  have hm := ordinary_mean h.realization ht
  have hv (μ : State) : value (Q t) f μ = ∫ w, payoff f (U μ t w) ∂P := by
    rw [value,← hl]
    exact integral_map_of_stronglyMeasurable (hu μ t)
      (show StronglyMeasurable (payoff f) from hf.obs_meas.neg.exp.stronglyMeasurable)
  have hobs (μ : State) :
      Integrable (fun w => obs f (U μ t w)) P ∧
      (∫ w, obs f (U μ t w) ∂P) = ∫ y, smooth t f y ∂μ.toMeasure := by
    obtain ⟨hi,he⟩ := hm μ f L hf
    rw [← hl] at hi he
    rw [integral_map_of_stronglyMeasurable (hu μ t) hf.obs_meas.stronglyMeasurable] at he
    exact ⟨(integrable_map_measure hf.obs_meas.aestronglyMeasurable
      (hu μ t).aemeasurable).mp hi,he⟩
  intro μ ν
  have hle : μ.toMeasure ≤ (μ+ν).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  have hs : delta (Q t) f μ ν ≤
      (∫ y, smooth t f y ∂(μ+ν).toMeasure) - ∫ y, smooth t f y ∂μ.toMeasure := by
    rw [delta,hv,hv,← (hobs (μ+ν)).2,← (hobs μ).2,
      ← integral_sub (payoff_integrable (hu μ t) hf) (payoff_integrable (hu (μ+ν) t) hf),
      ← integral_sub (hobs (μ+ν)).1 (hobs μ).1]
    apply integral_mono_ae
      ((payoff_integrable (hu μ t) hf).sub (payoff_integrable (hu (μ+ν) t) hf))
      ((hobs (μ+ν)).1.sub (hobs μ).1)
    filter_upwards [ho μ (μ+ν) hle] with w hw
    exact payoff_lipschitz hf (hw t)
  refine hs.trans ?_
  rw [FiniteMeasure.toMeasure_add]
  by_cases hi : Integrable (smooth (t:ℝ) f) (μ.toMeasure + ν.toMeasure)
  · obtain ⟨hi₁,hi₂⟩ := integrable_add_measure.mp hi
    rw [integral_add_measure hi₁ hi₂,add_sub_cancel_left]
  have hn (η : State) : 0 ≤ ∫ y, smooth t f y ∂η.toMeasure := by
    rw [← (hobs η).2]
    exact integral_nonneg fun w => hf.obs_nn _
  rw [integral_undef hi]
  exact (sub_nonpos.mpr (hn μ)).trans (hn ν)

end Unified.Hit27
