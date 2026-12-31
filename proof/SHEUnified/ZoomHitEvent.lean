import Unified.Local17.BorelEquality
import Unified.Local17.FocusedMany
import Unified.Local17.Realization

/-! The same event is used for the original fixed-time density and for the
transition kernel. Injectivity encodes distinct points even for an infinite
boundary. The Borel structure in the conclusion is the weak one. -/
open MeasureTheory ProbabilityTheory Set SheTheorem Unified
open Unified.Local17.Physical
open scoped NNReal ENNReal ENat

namespace SHEUnified.ZoomHits
universe v

def distinctHits (m : ℕ) (f : ℝ → ℝ≥0) : Prop :=
  ∃ x : Fin m → ℝ, (∀ i, x i ∈ frontier {y | f y = 0} ∩ Ioo (-1) 1) ∧
    Function.Injective x

noncomputable def H (K : Law) (m : ℕ) (μ : FM) : ℝ := (K 1 μ).real (unitMany m)

theorem unit_iff_density {ν : FM} {f : ℝ → ℝ≥0} (hf : Continuous f)
    (rep : (ν : Measure ℝ) = Paths.densityMeasure f) (m : ℕ) :
    ν ∈ unitMany m ↔ distinctHits m f := by
  exact many_boundary_density hf rep (Ioo (-1) 1) m

theorem hit_borel (K : Law) (m : ℕ) :
    @MeasurableSet FM (borel FM) (unitMany m) ∧
      @Measurable FM ℝ (borel FM) inferInstance (H K m) := by
  rw [← giry_eq_weak]
  exact ⟨many_boundary_borel m isOpen_Ioo, many_probability_borel K m⟩

theorem density_probability {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Law} {μ : FM} {X : Ω → FM} (hX : Measurable X) (law : P.map X = K 1 μ)
    (f : Ω → ℝ → ℝ≥0)
    (reg : ∀ᵐ ω ∂P, Continuous (f ω) ∧ (X ω : Measure ℝ) = Paths.densityMeasure (f ω))
    (m : ℕ) :
    P.real {ω | distinctHits m (f ω)} = H K m μ := by
  have eq : {ω | distinctHits m (f ω)} =ᵐ[P] X ⁻¹' unitMany m := by
    filter_upwards [reg] with ω h
    exact (unit_iff_density h.1 h.2 m).symm
  have event : MeasurableSet (unitMany m) := many_unit_borel m
  rw [H, ← law, measureReal_def, measureReal_def, Measure.map_apply hX event]
  exact congrArg ENNReal.toReal (measure_congr eq)

/-- Every finite start has a density realization, with a single random
profile for all the counts. This includes the absorbing zero start. -/
theorem actual_density {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) (μ : FM) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → FM) (f : Ω → ℝ → ℝ≥0),
      Measurable X ∧ P.map X = K 1 μ ∧ (∀ x, Measurable fun ω => f ω x) ∧
      (∀ᵐ ω ∂P, Continuous (f ω) ∧ (X ω : Measure ℝ) = Paths.densityMeasure (f ω)) ∧
      ∀ m, P.real {ω | distinctHits m (f ω)} = H K m μ := by
  obtain ⟨Ω,s,P,F,X,u,pr,path,law,_⟩ := (actual_states actual).1 μ
  obtain ⟨f,mf,reg⟩ := path.fixed 1 one_pos
  have hx : Measurable (X 1) := path.adapted.measurable
  exact ⟨Ω,s,P,pr,X 1,f,hx,law 1,mf,reg,density_probability hx (law 1) f reg⟩

variable {Ω : Type v} [s : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 s} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_probability {W : WhiteNoise P F} (sol : Gaussian.Solution W γ μ X u)
    (f : Ω → ℝ → ℝ≥0)
    (reg : ∀ᵐ ω ∂P, Continuous (f ω) ∧ (X 1 ω : Measure ℝ) = Paths.densityMeasure (f ω))
    (m : ℕ) :
    P.real {ω | distinctHits m (f ω)} = H (Shift.whiteKernel.{v} sol.admissible) m μ := by
  exact density_probability sol.paths.adapted.measurable
    (Shift.white_from_state (Shift.white_start_iff.mp sol).2 1) f reg m

theorem jump_probability {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (sol : Stable.LocalSolution D γ μ X u) (f : Ω → ℝ → ℝ≥0)
    (reg : ∀ᵐ ω ∂P, Continuous (f ω) ∧ (X 1 ω : Measure ℝ) = Paths.densityMeasure (f ω))
    (m : ℕ) :
    P.real {ω | distinctHits m (f ω)} =
      H (Shift.jumpKernel.{v} (b := a) sol.admissible) m μ := by
  exact density_probability sol.paths.adapted.measurable
    (Shift.jump_from_state (Shift.jump_start_iff.mp sol).2 1) f reg m

end SHEUnified.ZoomHits
