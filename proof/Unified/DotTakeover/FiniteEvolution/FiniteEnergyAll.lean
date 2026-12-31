import Unified.DotTakeover.FiniteEvolution.FiniteMomentFast
import Unified.Local20.SingleState
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
set_option maxHeartbeats 400000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight
attribute [local irreducible] stage X deterministic finiteRead marked
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {k : ℕ} {a γ : ℝ} {δ : Index}
variable [IsProbabilityMeasure P] [F.IsComplete P]
  (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
  (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "uₖ" => stage D L μ b hk hg

theorem sq_eLp {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {f : A → E} {μ : Measure A} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

theorem stage_energy_nat (T : ℕ) :
    (∫⁻ ω, ∫⁻ z : Plane, (ENNReal.ofReal (uₖ z.1.toNNReal ω z.2 : ℝ))^2
      ∂Clock.spaceTime T ∂P) < ∞ := by
  have h := stage_L2_random D L μ b hk hg T
  have hv := stage_pred D L μ b hk hg
  have hr := stage_rep D L μ b hk hg
  have ha : (∫⁻ ω, ‖X T uₖ ω‖ₑ^2 ∂P) < ∞ := by
    rw [← sq_eLp h.aestronglyMeasurable]
    exact ENNReal.pow_lt_top h.eLpNorm_lt_top
  have he : (fun ω => ‖X T uₖ ω‖ₑ^2) =ᵐ[P]
      (fun ω => ∫⁻ z : Plane, (ENNReal.ofReal (uₖ z.1.toNNReal ω z.2 : ℝ))^2 ∂Clock.spaceTime T) := by
    filter_upwards [X_ae T hv hr] with ω hw
    rw [Lp.eNorm_def,sq_eLp (Lp.aestronglyMeasurable (X T uₖ ω))]
    apply lintegral_congr_ae
    filter_upwards [hw] with z hz
    rw [hz,value,Real.eNorm_of_nonneg (NNReal.coe_nonneg _)]
    rfl
  exact (lintegral_congr_ae he.symm).trans_lt ha

theorem stage_energy (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ z : Plane, (ENNReal.ofReal (uₖ z.1.toNNReal ω z.2 : ℝ))^2
      ∂Clock.spaceTime T ∂P) < ∞ := by
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hm : Clock.spaceTime T ≤ Clock.spaceTime n := by
    unfold Clock.spaceTime
    exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn)) le_rfl) le_rfl
  exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono' hm le_rfl)
    (stage_energy_nat D L μ b hk hg n)

#print axioms stage_energy_nat
#print axioms stage_energy
end SHEClosed.Actual.Takeover
