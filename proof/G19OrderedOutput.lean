import G19GapClockRoot
import G19DUpper
import G19DProduct

open Filter Set MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Stable
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {α γ : ℝ}
    {U Z : Paths.Process Ω} {u z : Paths.Field Ω}

/-- All clock and heat bounds refer to this very increment, on this basis. -/
structure Readout (P : Measure Ω) (α γ : ℝ) (δ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u z : Paths.Field Ω) : Prop where
  coefficient : ∀ s w y,
    (source α γ u z s w y : ℝ)^α =
      ((u s w y : ℝ) + z s w y)^(α*γ) - (u s w y : ℝ)^(α*γ) ∧
    (z s w y : ℝ)^(α*γ) ≤ (source α γ u z s w y : ℝ)^α
  clock : RegularizedBounds.RootMoment P α (source α γ u z)
  heat : ∀ t : ℝ, 0 ≤ t → ∀ A : Set ℝ, MeasurableSet A →
    (∫ w, (Z t.toNNReal w).toMeasure.real A ∂P) =
      if t = 0 then δ.toMeasure.real A else Theory03.Forward.gapPair δ t A

/-- The upper process is the literal pointwise sum. No equality of the
two marginal drivers or choice of a special zero lower version is needed. -/
structure WhiteOutput (W B A : WhiteNoise P F) (γ : ℝ) (μ δ : FiniteMeasure ℝ)
    (U Z : Paths.Process Ω) (u z : Paths.Field Ω) : Prop where
  pair : whitePair W B
  lower : Gaussian.WeakSolution W γ μ U u
  upper : Gaussian.WeakSolution A γ (μ+δ) (U+Z) (u+z)
  paths : Paths.WeakData P F 2 δ Z z
  increment : ∃ pg : Paths.PredictableField F.predictable (source 2 γ u z),
    ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf
  bounds : Readout P 2 γ δ Z u z

structure MarkedOutput (D B A : MarkedPRM a P F) (γ : ℝ) (μ δ : FiniteMeasure ℝ)
    (U Z : Paths.Process Ω) (u z : Paths.Field Ω) : Prop where
  pair : markedPair D B
  lower : LocalWeakSolution D γ μ U u
  upper : LocalWeakSolution A γ (μ+δ) (U+Z) (u+z)
  paths : Paths.WeakData P F a.val δ Z z
  increment : ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ Z (source a.val γ u z) f
  bounds : Readout P a.val γ δ Z u z

theorem white_output {W B A : WhiteNoise P F}
    (p : whitePair W B) (hu : Gaussian.WeakSolution W γ μ U u)
    (hz : Paths.WeakData P F 2 δ Z z)
    {pg : Paths.PredictableField F.predictable (source 2 γ u z)}
    (eq : ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf)
    (s : WhiteSubstitution W B A γ u z) :
    WhiteOutput W B A γ μ δ U Z u z := by
  have hx := white_upper hu hz eq s
  have he : ∀ᵐ w ∂P, ∀ t, (U+Z) t w = U t w + Z t w := ae_of_all _ fun _ _ => rfl
  have x : orderedWeak none γ P F (μ+δ) (U+Z) := ⟨A,u+z,hx⟩
  have l : orderedWeak none γ P F μ U := ⟨W,u,hu⟩
  exact ⟨p,hu,hx,hz,⟨pg,eq⟩,fun t w y => coefficient_exact (by norm_num : (0:ℝ)<2)
    hu.admissible.1 (u t w y) (z t w y),white_gap_expected_root hx hu he hz.predictable hz.leftDensity,
    (original_difference_heat x l he).2⟩

theorem marked_output {D B A : MarkedPRM a P F}
    (p : markedPair D B) (hu : LocalWeakSolution D γ μ U u)
    (hz : Paths.WeakData P F a.val δ Z z)
    (eq : ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ Z (source a.val γ u z) f)
    (s : MarkedSubstitution D B A γ u z) :
    MarkedOutput D B A γ μ δ U Z u z := by
  have hx := marked_upper hu hz eq s
  have he : ∀ᵐ w ∂P, ∀ t, (U+Z) t w = U t w + Z t w := ae_of_all _ fun _ _ => rfl
  have x : orderedWeak (some a) γ P F (μ+δ) (U+Z) := ⟨A,u+z,hx⟩
  have l : orderedWeak (some a) γ P F μ U := ⟨D,u,hu⟩
  exact ⟨p,hu,hx,hz,eq,fun t w y => coefficient_exact (zero_lt_one.trans a.property.1)
    hu.admissible.1 (u t w y) (z t w y),marked_gap_expected_root hx hu he hz.predictable hz.leftDensity,
    (original_difference_heat x l he).2⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.Readout
#print axioms SHEUnified.Group19.Triangle.Readout
#check @SHEUnified.Group19.Triangle.WhiteOutput
#print axioms SHEUnified.Group19.Triangle.WhiteOutput
#check @SHEUnified.Group19.Triangle.MarkedOutput
#print axioms SHEUnified.Group19.Triangle.MarkedOutput
#check @SHEUnified.Group19.Triangle.white_output
#print axioms SHEUnified.Group19.Triangle.white_output
#check @SHEUnified.Group19.Triangle.marked_output
#print axioms SHEUnified.Group19.Triangle.marked_output
