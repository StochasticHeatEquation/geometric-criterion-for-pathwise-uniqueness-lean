import Unified.Local20.WindowGeometry

/-! Direct corollaries for the actual signed initial data, Jordan parts
and the residual integral written in the original coordinates. -/
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ}


theorem actual_data (px : Stable.LocalSolution D γ μ X u) (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (k x : ℝ) :
    let σ := signed X Y τ h k x
    Measurable[hτ.measurableSpace] (fun ω => (σ ω).totalVariation) ∧
    (∀ A : Set ℝ, MeasurableSet A → Measurable[hτ.measurableSpace] (fun ω => σ ω A)) ∧
    Integrable (fun ω => (σ ω).totalVariation.real univ) P ∧
    Measurable[hτ.measurableSpace] (posStart ∘ σ) ∧
    Measurable[hτ.measurableSpace] (negStart ∘ σ) ∧
    Integrable (fun ω => ((posStart (σ ω)).mass : ℝ)) P ∧
    Integrable (fun ω => ((negStart (σ ω)).mass : ℝ)) P := by
  have ix := (mass_stop px hτ).1
  have iy := (mass_stop py hτ).1
  have hs := stopped_data hτ hh k x px.paths py.paths ix iy
  dsimp only at hs
  rw [unit_zero] at hs
  exact ⟨hs.1,hs.2.1,hs.2.2,stopped_jordan hτ hh k x px.paths py.paths ix iy⟩

theorem physical_witness (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) (hG : G ≤ hτ.measurableSpace)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    let k := exponent a.val γ
    witness G hτ.measurableSpace P (zoom u h k τ x - zoom v h k τ x)
      (fun ω p => (h:ℝ)^(-k) * HeatStart.evolve
        (variationState (X (τ ω) ω) (Y (τ ω) ω)) (h*p.1) (x+Real.sqrt h*p.2))
      (fun ω => (h:ℝ)^(-k*a.val) *
        ∫ p, cost u v a.val γ B k h (τ ω) x ω p ∂physical h (τ ω))
      a.val (errorCost (stableCost a)) := by
  have hw := geometric_comparison px py hτ hh x hG hB hsmall
  have hp : (0:ℝ) < h := hh
  unfold result signed at hw
  rw [show variationHeat (startAt (sample X τ) (sample Y τ) h (exponent a.val γ) x) = _
        from funext fun w => funext (heat_eq (sample X τ) (sample Y τ) hp (exponent a.val γ) x w),
      show rawClock u v a.val γ B (exponent a.val γ) h (fun w => τ w) x = _ from
        funext (balanced_clock u v hp a.val γ B _ (exponent_balance a px.admissible.2)
          (fun w => τ w) x)] at hw
  exact hw

end Unified.Local20.Window
#check Unified.Local20.Window.physical_witness
#print axioms Unified.Local20.Window.physical_witness
