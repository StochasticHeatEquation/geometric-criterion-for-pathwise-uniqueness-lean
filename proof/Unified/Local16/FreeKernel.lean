import Unified.Local16.FreeSegment
import Unified.ResolveSemigroup

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}

open ProbabilityTheory Unified.Shift
variable {n : ℕ} {ψ : Fin n → ℝ → ℝ} {d : Fin n → ℝ}

theorem freeTarget_meas (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) (B : ℝ) :
    MeasurableSet (freeTarget ψ d B) := by
  have key {g : ℝ → ℝ} (hg : Measurable g) (hn : 0 ≤ g) :
      Measurable (fun μ : FiniteMeasure ℝ => pair μ g) := by
    have hi := (Measure.measurable_lintegral hg.ennreal_ofReal).comp
      (show Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) from measurable_subtypeVal)
    convert hi.ennreal_toReal using 1
    funext ν
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable
  have hh : MeasurableSet {ξ : FiniteMeasure ℝ | ∀ i, 2*d i ≤ pair ξ (ψ i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (key (hf i).test.1.continuous.measurable (hf i).nonneg)
  exact hh.inter (measurableSet_le (key (continuous_heatKernel (by norm_num : (0:ℝ)<32)).measurable
    (heatKernel_nonneg 32)) measurable_const)

variable {K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)} {F : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
theorem free_kernel (h : P.map (X T) = K μ) (ha : Adapted F X)
    (hf : ∀ i, Bright (ψ i)) (hu : 1/2 ≤ P.real {w | X T w ∈ freeTarget ψ d b}) :
    1/2 ≤ (K μ).real (freeTarget ψ d b) := by
  rw [← h,measureReal_def,Measure.map_apply ((ha T).mono (F.le T) le_rfl) (freeTarget_meas hf d b)]
  exact hu

/-- The lower bound at each deterministic state gives an inequality on every
past event where the starting state satisfies both required bounds. -/
theorem free_conditional [F.IsComplete P] {ξ : Ω → FiniteMeasure ℝ} {u : Paths.Field Ω}
    {α : ℝ} {τ : Ω → ℝ≥0} {B : Set Ω} {c D : ℝ}
    (h : Transition P F X T K) (hp : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (hB : MeasurableSet[hτ.measurableSpace] B) (hf : ∀ i, Bright (ψ i))
    (hk : ∀ ν : FiniteMeasure ℝ, c*M ≤ pair ν g → pair ν (heatKernel 64) ≤ D*M →
      1/2 ≤ (K ν).real (freeTarget ψ d b))
    (hs : ∀ᵐ w ∂P.restrict B, c*M ≤ pair (state τ X w) g ∧
      pair (state τ X w) (heatKernel 64) ≤ D*M) :
    (1/2:ℝ) * P.real B ≤ P.real (B ∩ path τ X T ⁻¹' freeTarget ψ d b) := by
  have he := h.event hτ hp hB (freeTarget_meas hf d b)
  have hv : ENNReal.ofReal (1/2) * P B ≤ P (B ∩ path τ X T ⁻¹' freeTarget ψ d b) := by
    rw [he,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [hs] with w hw
    exact (ENNReal.ofReal_le_ofReal (hk _ hw.1 hw.2)).trans ENNReal.ofReal_toReal_le
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at ht
  exact ht

end Unified.Local16.Control
