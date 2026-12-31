import Unified.DotTakeover.Survival.G19OriginalPaths
import Unified.DotTakeover.Survival.G19BDifference

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical Unified.Local18 Unified.Shift
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Z : Paths.Process Ω} {δ : FM} {α γ R C : ℝ}

/-- Data of the specified difference on the original basis. Both marginal
solutions include their actual drivers. The lower solution may start at zero.
No canonical zero process, ordinary power law for Z, new time change, or
extra expectation bound is required. -/
def OriginalGap (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (δ : FM) (Z : Paths.Process Ω) (α γ : ℝ) : Prop :=
  ∃ (ν : FM) (X U : Paths.Process Ω) (x u z : Paths.Field Ω),
    (∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) ∧
    Paths.PredictableField F.predictable z ∧ Paths.RepresentsLeft P Z z ∧
    ((α = 2 ∧ ∃ A W V : WhiteNoise P F,
        Gaussian.WeakSolution A γ (ν+δ) X x ∧
        Gaussian.WeakSolution W γ ν U u ∧
        IndepFun (fun w B => W.value B w) (fun w B => V.value B w) P ∧
        ∃ hp : Paths.PredictableField F.predictable (amplitude 2 (2*γ) u z),
          WhiteEquationAt V δ Z (amplitude 2 (2*γ) u z) hp) ∨
     (∃ a : Stable.Index, α = a.val ∧ ∃ A D V : Stable.MarkedPRM a P F,
        Stable.LocalWeakSolution A γ (ν+δ) X x ∧
        Stable.LocalWeakSolution D γ ν U u ∧ IndepFun D.N V.N P ∧
        JumpEquationAt V δ Z (amplitude a.val (a.val * γ) u z)))

set_option maxHeartbeats 1400000 in
/-- Same process at every stage, including the heat readings and the
stochastic integral input. Independence is part of the coupling data but
the estimate only consumes the marginal laws and the increment equation. -/
theorem original_gap_read_laplace (h : OriginalGap P F δ Z α γ)
    (hr : 4 ≤ R) (hc : 0 < C) (spec : windowConstants R C α γ) :
    ReadPaths P F Z δ ∧ laplaceData P F Z α γ R C := by
  obtain ⟨ν,X,U,x,u,z,split,pz,lz,hnoise⟩ := h
  rcases hnoise with ⟨rfl,A,W,V,top,low,_,hp,eq⟩ | ⟨a,rfl,A,D,V,top,low,_,eq⟩
  · have ax : orderedWeak none γ P F (ν+δ) X := ⟨A,x,top⟩
    have au : orderedWeak none γ P F ν U := ⟨W,u,low⟩
    have az := original_difference_paths (gaussian_paths top) (gaussian_paths low) split pz lz
    have hz := (original_difference_heat ax au split).1
    refine ⟨hz,mixed_laplace (i := none) (γ := γ) (μ := ν+δ) (δ := δ) ax split ?_ hr hc spec⟩
    exact ⟨u,z,lower_density (Local17.Zoom.start_of_weak low).1.paths,az,V,hp,eq⟩
  · have ax : orderedWeak (some a) γ P F (ν+δ) X := ⟨A,x,top⟩
    have au : orderedWeak (some a) γ P F ν U := ⟨D,u,low⟩
    have az := original_difference_paths (stable_paths top) (stable_paths low) split pz lz
    have hz := (original_difference_heat ax au split).1
    refine ⟨hz,mixed_laplace (i := some a) (γ := γ) (μ := ν+δ) (δ := δ) ax split ?_ hr hc spec⟩
    exact ⟨u,z,lower_density (Local17.Zoom.Jump.start_of_local low).1.paths,az,V,eq⟩

/-- One pair of constants for both alternatives, chosen before the basis or
the starts. The second conjunct of shortAndCompact uses the original p₄. -/
theorem difference_survival_literal {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1 / α ≤ γ ∧ γ < 1) :
    ∃ D R : ℝ, 0 < D ∧ 4 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {δ : FM} {Z : Paths.Process Ω},
        ((∃ (z : Paths.Field Ω) (K : Law), Theory15.BoundaryPower P F δ Z z K α γ) ∨
          OriginalGap P F δ Z α γ) →
        shortAndCompact P Z δ (powerIndex α γ) D R := by
  obtain ⟨R,C,hr,hc,spec⟩ := choose_constants α γ
  obtain ⟨hd,hj⟩ := exponent_data ha hg
  refine ⟨laplaceCost (α-α*γ) (α*γ) C,R,laplaceCost_pos hc _ _,hr,?_⟩
  intro Ω m P pr F ic rc δ Z h
  have data : ReadPaths P F Z δ ∧ laplaceData P F Z α γ R C := by
    rcases h with ⟨z,K,sol⟩|gap
    · exact ⟨power_paths sol,power_laplace hr hc spec sol⟩
    exact original_gap_read_laplace gap hr hc spec
  exact both_of_short
    (survival_from_poles data.1 (by linarith) hd hj hc (slabs_of_laplace data.1 hc data.2))
    (laplaceCost_pos hc _ _) hr

end SHEUnified.Group19
end

#check @SHEUnified.Group19.OriginalGap
#print axioms SHEUnified.Group19.OriginalGap
#check @SHEUnified.Group19.original_gap_read_laplace
#print axioms SHEUnified.Group19.original_gap_read_laplace
#check @SHEUnified.Group19.difference_survival_literal
#print axioms SHEUnified.Group19.difference_survival_literal
