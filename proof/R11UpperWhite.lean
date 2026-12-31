import R11WhitePair
import Unified.Local16.UniformClockRootPaths
import L43L08.Paths

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16.ClockRoot (WhiteEquation MarkedEquation)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.Strong (Fixed)
open SHEClosed.Actual (amplitude amplitude_pred)
open Unified.Theory10 Unified.Couple.Lip SHEUnified.R2
open scoped NNReal ENNReal Unified.Conv
namespace DotCM.Order43
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u v : Paths.Field Ω}
    {T : ℝ≥0} {A : Set Ω}

open Unified.Group16Stop Unified.LinearInputs16 Unified.Physical27
open OrderChain.StabilityB.Bridge
variable {W : WhiteNoise P F} {b : Fixed 2}

/-- The scalar source in physical units, including the Walsh normalization. -/
def shifted (Q : NoiseSet) (b : Fixed 2) (γ : ℝ) (v : Paths.Field Ω) :=
  onBox Q (Real.sqrt 2 / Real.sqrt (volume.real Q.carrier))
    (castField (amplitude b.scheme γ v))

/-- Only the upper equation is left to identify from translation of the reader. -/
def UpperWhite (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (Q : NoiseSet) (v : Paths.Field Ω) (T : ℝ≥0) : Prop :=
  ∃ (p : Tail.Pred F (Conv.integrand T 1 (amplitude b.scheme γ v)))
    (f : ∀ᵐ ω ∂P, Tail.clock 2 0 T (Conv.integrand T 1 (amplitude b.scheme γ v)) ω ≠ ∞)
    (M : ℝ≥0 → Ω → Conv.Space), Tail.Walsh W Conv.basis p f M ∧
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal ω z.2 : ℝ) =
      HeatStart.evolve μ z.1 z.2 +
        Group16Stop.source (stableHeat none) T (spatialDomain none)
          (asSource T (shifted Q b γ v) (DS5.L08Gate.zeroAtoms F) ω) z + M T ω z

theorem physical_white (Q : NoiseSet)
    (sol : WhitePath W b.scheme γ μ X u) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (pv : Paths.PredictableField F.predictable v)
    (sq : ∀ᵐ ω ∂P, MemLp (slice (castField v) ω) 2 (Clock.spaceTime T))
    (up : UpperWhite W b γ μ Q v T) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2 := by
  have q : WhiteEquation W b.scheme γ μ X u := ⟨sol.data,sol.equation⟩
  obtain ⟨N,ju,eu⟩ := Conv.RootPath.white_mild q T
  obtain ⟨_,_,M,jv,ev⟩ := up
  have src : ScalarData P F T none (shifted Q b γ v) :=
    box_scalar Q _ (cast_pred (amplitude_pred b.scheme γ pv))
      (sq.mono fun _ hw => amplitude_square b hg hl pv hw)
  have hp : ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, 0 ≤ shifted Q b γ v ω z :=
    ae_of_all _ fun _ => ae_of_all _ fun _ =>
      indicator_nonneg (fun _ _ => mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (NNReal.coe_nonneg _)) _
  exact white_pair W b hg hl sol.data.predictable pv src hp ju jv
    (fun _ p => HeatStart.evolve μ p.1 p.2) (eu.mono fun _ k => k.2.2.2) ev

theorem ordinary_square (sol : WhitePath W b.scheme γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, MemLp (slice (castField u) ω) 2 (Clock.spaceTime T) := by
  have q : WhiteEquation W b.scheme γ μ X u := ⟨sol.data,sol.equation⟩
  obtain ⟨M,_,eu⟩ := Conv.RootPath.white_mild q T
  filter_upwards [eu] with ω h
  exact (memLp_congr_ae (Conv.field_ae h.2.2.1)).mpr
    ((Lp.memLp (Conv.init T μ + M T ω)).mono_measure (time_le T))

end DotCM.Order43
