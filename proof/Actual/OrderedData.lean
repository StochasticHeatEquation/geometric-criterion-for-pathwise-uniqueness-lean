import Actual.PathOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {W : WhiteNoise P F} {D : MarkedPRM δ P F}

structure WhitePath (W : WhiteNoise P F) (b : Scheme 2) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop where
  range : 1/(2:ℝ) ≤ γ ∧ γ < 1
  data : Paths.WeakData P F 2 μ X v
  equation : ∀ f, ∀ hf : Gaussian.IsTest f,
    Gaussian.WeakIdentity W 1 μ X (amplitude b γ v) (amplitude_pred b γ data.predictable) f hf

structure MarkedPath (D : MarkedPRM δ P F) (b : Scheme δ.val) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop where
  range : 1/δ.val ≤ γ ∧ γ < 1
  data : Paths.WeakData P F δ.val μ X v
  equation : ∀ f, Gaussian.IsTest f → LocalIdentity D 1 μ X (amplitude b γ v) f

theorem white_power_path (h : WhitePath W .power γ μ X v) : Gaussian.WeakSolution W γ μ X v :=
  ⟨h.range,h.data,fun f hf => power_identity h.data.predictable f hf (h.equation f hf)⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_power_path (h : MarkedPath D .power γ μ X v) : LocalWeakSolution D γ μ X v := by
  refine ⟨h.range,h.data,fun f hf => ?_⟩
  have eq : (fun z : Ω × Point => markField 1 (amplitude (.power (α:=δ.val)) γ v) f z.1 z.2) =
      (fun z => markField γ v f z.1 z.2) := by
    ext z
    simp only [markField,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  have he := h.equation f hf
  unfold LocalIdentity at he
  rw [eq] at he
  exact he

theorem white_original (h : WhitePath W .power γ μ X v) (hμ : μ ≠ 0) :
    Gaussian.Solution W γ μ X v :=
  (Regularity.gaussian_iff hμ).mpr (white_power_path h)

theorem marked_original (h : MarkedPath D .power γ μ X v) (hμ : μ ≠ 0) :
    LocalSolution D γ μ X v :=
  (Regularity.stable_iff hμ).mpr (marked_power_path h)

end SHEClosed.Actual.Tight.Series
