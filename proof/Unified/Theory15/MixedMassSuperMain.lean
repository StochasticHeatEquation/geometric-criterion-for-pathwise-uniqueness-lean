import Unified.Theory15.MixedMassSuperVersions

/- The unweighted mass, with both original scalar integral conventions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open RegularizedBounds (mass)
namespace Unified.Theory15
open Local16.ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω} {X : Paths.Process Ω}

/-- The actual stochastic term, with the original driver. -/
def ConstantIntegral (d : Driver P F a) (b : Paths.Field Ω) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  match d with
  | .white W => ∃ (p : PredictableField F (Gaussian.integrand 1 b 1))
      (l : LocallySquareIntegrable P (Gaussian.integrand 1 b 1)),
      I = (fun t ω => Real.sqrt 2 * localIntegral W p l t ω) ∧
      ∀ ω, Continuous (fun t => I t ω)
  | .marked D => Stable.Compensated D (Stable.timeMarkField 1 b 1) I

def ConstantVersion (d : Driver P F a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (b : Paths.Field Ω) : Prop :=
  ∃ I, ConstantIntegral d b I ∧ LocalVersion F P I ∧
    ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + I t ω

def Terminal (d : Driver P F a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (b : Paths.Field Ω) : Prop :=
  match d with
  | .white W => RegularizedBounds.WhiteTerminal W μ X b
  | .marked D => RegularizedBounds.JumpTerminal D μ X b

variable {d : Driver P F a} {c : Scheme a}

theorem constant_and_terminal (q : d.Equation c γ μ X u) :
    Paths.WeakData P F a μ X u ∧
      ConstantVersion d μ X (amplitude c γ u) ∧ Terminal d μ X (amplitude c γ u) := by
  cases d with
  | white W =>
    change WhiteEquation W c γ μ X u at q
    have g := Gaussian.root_input W q
    obtain ⟨p,l,hc,hv,he⟩ := white_constant_version q.choose g
    exact ⟨q.choose,⟨_,⟨p,l,rfl,hc⟩,hv,he⟩,RegularizedBounds.white_terminal q.choose g⟩
  | @marked δ D =>
    change MarkedEquation D c γ μ X u at q
    have g := Stable.root_input q
    obtain ⟨I,j,hv,he⟩ := jump_constant_version q.choose g
    exact ⟨q.choose,⟨I,j,hv,he⟩,RegularizedBounds.jump_terminal q.choose g⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem budget_of_version (data : Paths.WeakData P F a μ X u)
    {I : ℝ≥0 → Ω → ℝ} (h : LocalVersion F P I)
    (he : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + I t ω) :
    Supermartingale (mass X) F P ∧
      (∀ t, (∫⁻ ω, (X t ω : Measure ℝ) univ ∂P) ≤ μ.mass) ∧
      ∀ T, MassBudget P T μ u := by
  obtain ⟨τ,st,hm⟩ := h.stops
  obtain ⟨hs,hb⟩ := MassRead.super_of_local data.adapted data.initial he st hm
  exact ⟨hs,hb,RegularizedBounds.mass_budget data.adapted data.cadlag data.leftDensity
    data.predictable hb⟩

/-- Only the original solution is given. In particular no root integrability
    of the unstopped amplitude or expectation of the mass is supplied. -/
theorem mixed_mass_supermartingale (q : d.Equation c γ μ X u) :
    ConstantVersion d μ X (amplitude c γ u) ∧
    Supermartingale (mass X) F P ∧
    (∀ t, (∫⁻ ω, (X t ω : Measure ℝ) univ ∂P) ≤ μ.mass) ∧
    ∀ T, MassBudget P T μ u := by
  obtain ⟨data,h,_⟩ := constant_and_terminal q
  refine ⟨h,?_⟩
  obtain ⟨I,_,hv,he⟩ := h
  exact budget_of_version data hv he

theorem scheme_budget (q : d.Equation c γ μ X u) (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ p, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ∂Clock.spaceTime T ∂P) ≤
      (T:ℝ≥0∞) * μ.toMeasure univ :=
  (mixed_mass_supermartingale q).2.2.2 T

/-- Corollary only. This is the first invocation of a stopped-moment
    estimate after the construction of the mass budget. -/
theorem scheme_moments {T M : ℝ≥0} (hT : 0 < T) (h : Local16.RootAux.Admissible a γ)
    (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞)) (q : d.Equation c γ μ X u) :
    constant T a γ M ≠ ∞ ∧ Both d c γ T M μ u (constant T a γ M) :=
  scheme hT h hM q (scheme_budget q T)

end Unified.Theory15
