import Unified.Local18.JumpWindow
import Unified.Local18.LaplaceBudget

/-! The local exponential formula and purely spatial comparisons imply
the required quotas. The coefficient is evaluated at the physical time
1 - r + s, and the clock runs to r/2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def windowDrift (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R α j : ℝ)
    (n : ℕ) (l : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0:ℝ) (t:ℝ),
    ENNReal.ofReal (Real.exp (-(l * backwardWindow X a b R n s.toNNReal ω))) *
      ∫⁻ y : ℝ, ENNReal.ofReal (windowHeat (heatWindow a b R n) (stepTime n - s) y) ^ α *
        (u (1 - stepTime n + s).toNNReal ω y : ℝ≥0∞) ^ j

def FieldCosts (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a b R d j C : ℝ) (g : HeatGrid) : Prop :=
  SplitInputs P X a b R d j C g fun K n W f l =>
    let Q := P.restrict (lives X a b R d j C g n)
    let T := (stepTime n / 2).toNNReal
    let A := windowDrift X u a b R (d+j) j n l
    let Y := localHeat X a b R n
    LaplaceTest Q (backwardWindow X a b R n) A T l (d+j) ∧
      AEStronglyMeasurable (tilted Y f j l) W ∧
      (∫⁻ z, ENNReal.ofReal (tilted Y f j l z) ∂W) ≤ ENNReal.ofReal K * ∫⁻ ω, A T ω ∂Q

theorem costs_of_test (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P) {u : Paths.Field Ω}
    {a b R d j C : ℝ} {g : HeatGrid} (hc : 0 < C)
    (data : FieldCosts P X u a b R d j C g) : SliceCosts P X a b R d j C g := by
  obtain ⟨K,hk,hk',cost⟩ := data
  refine ⟨K,hk,hk',?_⟩
  intro n
  obtain ⟨hi,hz,W,fw,f,V,hf,if',support,drift,mw,sv,iv,mv,split⟩ := cost n
  refine ⟨hi,hz,W,fw,f,V,hf,if',support,?_,mw,sv,iv,mv,split⟩
  intro i
  obtain ⟨test,mf,link⟩ := drift i
  have hl : 0 < probe (barrier d j C n) i := by
    have := barrier_pos hc d j
    unfold probe barrier stepRatio
    positivity
  let Q := P.restrict (lives X a b R d j C g n)
  have hn (t) (_ : t ≤ (stepTime n / 2).toNNReal) : 0 ≤ᵐ[Q] backwardWindow X a b R n t := by
    filter_upwards with ω
    change 0 ≤ backwardWindow X a b R n t ω
    unfold backwardWindow
    split_ifs
    · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
    exact measureReal_nonneg
  have h₀ := (window_martingale p ad init fixed a b R n (lives_meas ad a b R d j C g n)).integrable 0
  have z := tilted_from_laplace hl hk h₀ hn test mf (support.mono fun _ h => h.1) hf link
  rw [backward_start] at z
  exact z

def whiteFieldCosts (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Gaussian.Solution W γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, FieldCosts P X u a b R (2-2*γ) (2*γ) C g

def jumpFieldCosts (α : Stable.Index) (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : Stable.MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Stable.LocalSolution N γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, FieldCosts P X u a b R (α.val-α.val*γ) (α.val*γ) C g

theorem white_costs_of_field {γ R C : ℝ} (hc : 0 < C)
    (h : whiteFieldCosts.{v} γ R C) : whiteCosts.{v} γ R C := by
  intro Ω m P pr F ic ir W μ X u sol a b hab
  obtain ⟨g,hs⟩ := h sol a b hab
  exact ⟨g,costs_of_test (white_means sol) sol.paths.adapted sol.paths.initial sol.paths.fixed hc hs⟩

theorem jump_costs_of_field {α : Stable.Index} {γ R C : ℝ} (hc : 0 < C)
    (tr : rootRule.{v} α) (h : jumpFieldCosts.{v} α γ R C) : jumpCosts.{v} α γ R C := by
  intro Ω m P pr F ic ir N μ X u sol a b hab
  obtain ⟨g,hs⟩ := h sol a b hab
  exact ⟨g,costs_of_test (jump_means sol (tr N)) sol.paths.adapted sol.paths.initial
    sol.paths.fixed hc hs⟩

end Unified.Local18
