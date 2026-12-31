import K3Moments

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}

open Unified.Theory06.Vague Physical
variable {γ : ℝ}

def Result (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0) (α γ : ℝ)
    (f : AbsorptionSign.Test) (g : Fin 2 → Ω → ℝ → ℝ) (X : Fin 2 → Paths.Process Ω)
    (l : ∀ δ : ℝ≥0, 0 < δ → Ω → ℝ) (C : ∀ δ : ℝ≥0, 0 < δ → ℝ) : Prop :=
  (∀ δ : ℝ≥0, ∀ hd : 0 < δ, Likelihood P F r δ (l δ hd) (C δ hd) ∧
    IsProbabilityMeasure (Theory05.Walsh.law P (l δ hd))) ∧
  (∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
    ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ δ : ℝ≥0, (δ:ℝ) = d → ∀ hd : 0 < δ,
    let Q := Theory05.Walsh.law P (l δ hd)
    ∀ i, Q.real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) (exponent α γ) 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ) ∧
  (∀ τ : ℝ, 0 < τ → ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
    let Q := Theory05.Walsh.law P (l δ hd)
    ∀ i, Q.real {w | R < zoomY δ (exponent α γ) (X i (r+δ) w)} < τ)

theorem common_short_jump {a : Index} (D : MarkedPRM a P F) (hl : 1/a.val ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    Result P F r a.val γ f g X
      (fun δ hd => L (shiftedD D r) (remove a 0 δ hd f.continuous sf hf))
      (fun δ hd => Real.exp ((Unified.Stable.intensity a).real
        (remove a 0 δ hd f.continuous sf hf).carrier)) := by
  have hk := (exponent_pos a.property.1 a.property.2.le hg).le
  refine ⟨fun δ hd => ⟨jump_moments D sf hf r δ hd,?_⟩,
    fixed_jump D hl hg hf sf hk r g μ X u sol mg ag⟩
  exact (n_past D sf hf r δ hd (@MeasurableSet.univ Ω (F r))).1
#print axioms common_short_jump
theorem common_short_white (W : WhiteNoise P F) (hl : 1/2 ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    Result P F r 2 γ f g X
      (fun δ _ => squareW W sf r δ)
      (fun δ _ => Real.exp (budget (-⇑f) 1 1 δ)) := by
  have hk := (exponent_pos (show (1:ℝ) < 2 by norm_num) le_rfl hg).le
  refine ⟨fun δ hd => ⟨square_moments W sf r δ,?_⟩,
    fixed_square W hl hg hf sf hk r g μ X u sol mg ag⟩
  exact (sq_past W sf r δ (@MeasurableSet.univ Ω (F r))).1
#print axioms common_short_white
end SHEUnified.K3.Fixed