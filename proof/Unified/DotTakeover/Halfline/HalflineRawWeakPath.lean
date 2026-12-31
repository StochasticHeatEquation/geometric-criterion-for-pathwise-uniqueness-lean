import Unified.DotTakeover.Halfline.HalflineRawWeak
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open Stable Limit Driven Slice PathSpace
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {δ : Index} {k : ℕ} (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "v" => rawStage D L μ b hk hg
local notation "X" => rawPath D L μ b hk hg
variable [F.IsComplete P]
theorem raw_weak :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ f g : ℝ →ᵇ ℝ, Probe f g →
      IntegrableOn (fun r : ℝ => ∫ x, g x ∂X r.toNNReal ω) (Ioc 0 (t:ℝ)) ∧
      (∫ x, f x ∂X t ω) = (∫ x, f x ∂X 0 ω) +
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), ∫ x, g x ∂X r.toNNReal ω) +
        pre D L b γ v (block 0 t f) ω := by
  have hv := raw_pred D L μ b hk hg
  filter_upwards [raw_cadlag D L μ b hk hg,raw_weak_density D L μ b hk hg]
    with ω hc hw t f g hp
  have he : (fun r : ℝ => ∫ x, g x ∂X r.toNNReal ω) =ᵐ[volume.restrict (Ioc 0 (t:ℝ))]
      (fun r => ∫ x, (v r.toNNReal ω x:ℝ) * g x) := by
    filter_upwards [ae_restrict_of_ae (current_eq_left hc.1),ae_restrict_mem measurableSet_Ioc] with r hr hs
    have h := (hc.2 r.toNNReal (Real.toNNReal_pos.mpr hs.1)).1
    rw [hr,h,Paths.densityMeasure,integral_withDensity_eq_integral_smul
      (field_at (eval_field hv ω) r.toNNReal)]
    rfl
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    simp [pre,finiteNoise,finiteRead,block]
  obtain ⟨hi,hEq⟩ := hw t ht f g hp
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,show X 0 ω = μ from ite_eq_left rfl]
  exact hEq

#print axioms raw_weak
end SHEClosed.Actual.Takeover.Unsmoothed
