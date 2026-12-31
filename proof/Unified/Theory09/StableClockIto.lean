import Unified.Theory09.ClockLocal

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}


variable [F.IsComplete P] [F.IsRightContinuous]

theorem stable_exponential_ito (S : LocalSolution D γ μ X u) :
    ExponentialIto P F (stableRate a) γ X u := by
  intro L R
  refine ⟨additiveClock a γ X u L R,additiveClock_zero ..,additive_local S L R,?_⟩
  filter_upwards [exp_noise S R] with ω hw t
  let Y := fun s => X s ω
  let r := massStop Y t L
  let B := noiseDrift (stableRate a) γ Y u ω R r
  have hB : B ≠ ∞ := (hw r).trans_ne ENNReal.ofReal_ne_top
  refine ⟨B.toNNReal, (ENNReal.coe_toNNReal hB).symm,?_⟩
  change laplace R (Y r) = laplace R (Y 0) +
    (laplace R (Y r) - laplace R (Y 0) - (B.toReal - heatCost Y R r)) -
    heatCost Y R r + (B.toNNReal:ℝ)
  rw [ENNReal.coe_toNNReal_eq_toReal]
  ring

theorem stable_noise_budget (S : LocalSolution D γ μ X u) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C / ((R:ℝ)+1)^2)
    (L : ℕ) (T : ℝ≥0) :
    let σ := fun ω => massStop (fun s => X s ω) T L
    let B := fun ω => noiseDrift (stableRate a) γ (fun s => X s ω) u ω R (σ ω)
    let J := fun ω => jumpMass D X u γ (test R) ω (σ ω)
    (∫⁻ ω, B ω ∂P) ≤ ENNReal.ofReal (budget C L R T) ∧
    (∫⁻ ω, J ω ∂P) ≤ ENNReal.ofReal (budget C L R T) ∧
    Integrable (fun ω => (B ω).toReal) P ∧ Integrable (fun ω => (J ω).toReal) P := by
  intro σ B J
  obtain ⟨G,_,hg,he⟩ := local_estimate S.paths.cadlag (stable_exponential_ito S) hC L R T hd
  obtain ⟨hj,hb,_,heq⟩ := mass_stop_compensation S T L R
  have hB : (∫⁻ ω, B ω ∂P) ≤ ENNReal.ofReal (budget C L R T) := (lintegral_mono_ae he).trans hg
  have hJ : (∫⁻ ω, J ω ∂P) ≤ ENNReal.ofReal (budget C L R T) := heq.le.trans hB
  exact ⟨hB,hJ,integrable_toReal_of_lintegral_ne_top hb
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB),integrable_toReal_of_lintegral_ne_top hj
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJ)⟩

theorem clock_via_ito (S : LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ :=
  stable_clock_of_ito S.paths
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1)
      (stable_exponential_ito S)

end Unified.Theory09
