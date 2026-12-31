import Actual.FinitePath
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg
variable [F.IsComplete P]
local notation "Xₖ" => finitePath D L μ b hk hg

/-- The finite approximation is càdlàg in the weak topology, with
pre-addition density at every positive left limit. -/
theorem stage_cadlag :
    ∀ᵐ ω ∂P, IsCadlag (fun t => Xₖ t ω) ∧
      ∀ t : ℝ≥0, 0 < t →
        (Function.leftLim (fun r => Xₖ r ω) t).toMeasure = Paths.densityMeasure (vₖ t ω) ∧
        (Xₖ t ω).toMeasure = Paths.densityMeasure (vₖ t ω) +
          jumpMass (Driven.observed D L ω) (marked b γ k vₖ ω) t := by
  filter_upwards [trace_at D L μ b hk hg,scalar_sides D L μ b hk hg,finite_identity D L μ b hk hg]
    with ω htr hs hi
  choose M hM ht using htr
  have e (r : ℝ≥0) (f : ℝ →ᵇ ℝ) :
      (∫ x, f x ∂Xₖ r ω) = scalar D L μ b hk hg true f ω r := ht r true f
  have hl (t : ℝ≥0) : Tendsto (fun r => Xₖ r ω) (𝓝[<] t) (𝓝 (M t)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [show (∫ x, f x ∂M t) = _ from ht t false f]
    exact (hs t false f).congr fun r => (e r f).symm
  refine ⟨⟨fun t => ?_,fun t => ⟨M t,hl t⟩⟩,fun t hp => ?_⟩
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [e]
    exact (hs t true f).congr fun r => (e r f).symm
  have := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  rw [leftLim_eq_of_tendsto (hl t)]
  exact ⟨hM t hp,by rw [at_positive D L μ b hk hg hp]; exact (hi t hp).1⟩

theorem stage_trace :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂Xₖ t ω) =
      (∫ x, HeatStart.evolve μ (t+1/(k:ℝ)) x * f x) +
      pre D L b γ vₖ (endTest true t f) ω := by
  filter_upwards [trace_at D L μ b hk hg] with ω h t f
  rw [← initial_test μ hk t f]
  exact (h t).choose_spec.2 true f

end SHEClosed.Actual.Slice
