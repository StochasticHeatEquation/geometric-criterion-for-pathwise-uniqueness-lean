import Unified.Local16.HeatSign
import Unified.Local16.TiltMild

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

def dampedInput (c : Control a) (T : ℝ≥0) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  c.decay s • Conv.integrand T c.γ u s ω y

omit m in
theorem transport_input (c : Control a) (hT : (T:ℝ) ≤ 1) (u : Paths.Field Ω)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    c.dampedInput T u s ω y = transport hT c.rate_nn (Conv.integrand T c.γ u s ω y) := by
  rw [dampedInput,Conv.integrand,map_smul,transport_atom,decay_rate,smul_comm]

def Damped (c : Control a) (hT : (T:ℝ) ≤ 1) (μ : FiniteMeasure ℝ)
    (u : Paths.Field Ω) (ω : Ω) (M : Space) : Prop :=
  ∃ U : Space, Conv.field T u ω =ᵐ[volume] U ∧
    discount c.rate_nn U = init T μ + M + c.remainder hT u ω U ∧
    (∀ᵐ p ∂volume, c.remainder hT u ω U p ≤ 0) ∧
    ∀ᵐ p ∂Clock.spaceTime T,
      c.decay p.1.toNNReal * (u p.1.toNNReal ω p.2 : ℝ) =
        HeatStart.evolve μ p.1 p.2 + M p + c.remainder hT u ω U p

theorem damped_of_rep (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hT : (T:ℝ) ≤ 1) {L : ℝ≥0 → Ω → Space} {ω : Ω}
    (hr : Conv.Represents T μ u (fun t w => L t w + c.heatDrift T u t w) ω) :
    c.Damped hT μ u ω (transport hT c.rate_nn (L T ω)) := by
  let U := init T μ + (L T ω + c.heatDrift T u T ω)
  let M := transport hT c.rate_nn (L T ω)
  let B := c.remainder hT u ω U
  have he : Conv.field T u ω =ᵐ[volume] U := hr.2.1
  have hd : discount c.rate_nn U = init T μ + M + B := by
    have ht : transport hT c.rate_nn U = init T μ + (M +
        transport hT c.rate_nn (c.heatDrift T u T ω)) := by
      unfold U M
      rw [map_add,map_add,transport_init]
    change discount c.rate_nn U + c.rate • op hT (discount c.rate_nn U) = _ at ht
    unfold B remainder
    rw [← add_sub_assoc,add_assoc (init T μ),← ht,add_sub_cancel_right]
  refine ⟨U,he,hd,c.remainder_nonpos hl hu hT ω he,?_⟩
  have hi := init_ae T μ
  rw [spaceTime_eq] at hi ⊢
  have ha := discount_ae c.rate_nn U
  rw [hd] at ha
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_of_ae he,hi,
    ae_restrict_of_ae (Lp.coeFn_add (init T μ + M) B),ae_restrict_of_ae (Lp.coeFn_add (init T μ) M),
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp hu' h₀ h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₀,← hu',Conv.field,indicator_of_mem h₃,factor_eq] at hp
  exact hp.symm

end Unified.Local16.Control
