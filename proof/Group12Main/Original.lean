import Unified.ClockStop
import Unified.Local16.RegBoundsActual
import Unified.Local18.ActualSurvival
import Unified.Theory09.OrderedPowerShortOrbit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open Unified.Shift.Endpoint
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace SHEUnified.Group12.Original
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {a γ : ℝ} {W : WhiteNoise P F} {e : Stable.Index} {D : Stable.MarkedPRM e P F}

section Equations
variable [F.IsComplete P] [F.IsRightContinuous]

/-- By identifying the two predictable integrands first, this transports
    the local square-integrability proof and the actual stochastic integral
    with no change of version, driver or filtration. -/
theorem as_white (h : Gaussian.WeakSolution W γ μ X u) :
    WhitePath W .power γ μ X u := by
  refine ⟨h.admissible,h.paths,fun f hf => ?_⟩
  let Eval (H : ℝ≥0 → Ω → ℝ → ℝ) (p : PredictableField F H) :=
    Integrable f μ.toMeasure ∧
    ∃ l : LocallySquareIntegrable P H, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Integrable f (X t ω).toMeasure ∧
      Integrable (deriv (deriv f)) (X t ω).toMeasure ∧
      IntegrableOn (Gaussian.drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
      Gaussian.pair (X t ω) f = Gaussian.pair μ f +
        (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), Gaussian.drift X f ω s) +
          Real.sqrt 2 * localIntegral W p l t ω
  have move {H J : ℝ≥0 → Ω → ℝ → ℝ} {p : PredictableField F H}
      {q : PredictableField F J} (eq : H = J) : Eval H p → Eval J q := by
    subst J
    exact id
  have e : Gaussian.integrand γ u (fun z => f z.2) =
      Gaussian.integrand 1 (amplitude (.power (α:=2)) γ u) (fun z => f z.2) := by
    funext t ω y
    simp only [Gaussian.integrand,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  exact move (p := Gaussian.predictable_integrand h.paths.predictable γ
      (hf.1.continuous.measurable.comp measurable_snd))
    (q := Gaussian.predictable_integrand (amplitude_pred (.power (α:=2)) γ h.paths.predictable) 1
      (hf.1.continuous.measurable.comp measurable_snd)) e (h.equation f hf)

theorem as_marked (h : Stable.LocalWeakSolution D γ μ X u) :
    MarkedPath D .power γ μ X u := by
  refine ⟨h.admissible,h.paths,fun f hf => ?_⟩
  have eq : (fun z : Ω × Stable.Point =>
      Stable.markField 1 (amplitude (.power (α:=e.val)) γ u) f z.1 z.2) =
      (fun z => Stable.markField γ u f z.1 z.2) := by
    funext z
    simp only [Stable.markField,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  unfold Stable.LocalIdentity
  rw [eq]
  exact h.equation f hf

theorem white_heat (h : Gaussian.WeakSolution W γ μ X u) :
    RegularizedBounds.Heat P F μ X u :=
  (Local16.white_regularized_bounds (as_white h) (le_refl μ.mass)).1.heat

theorem marked_heat (h : Stable.LocalWeakSolution D γ μ X u) :
    RegularizedBounds.Heat P F μ X u :=
  (Local16.marked_regularized_bounds (as_marked h) (le_refl μ.mass)).1.heat
end Equations

/-- Close the backward martingale at a strictly later pole. Then the
    projection argument includes t=1 and needs no density at that instant. -/
theorem poles (h : RegularizedBounds.Heat P F μ X u) : PoleMeans P F X := by
  intro n x
  let r := lag n / 2
  have hr : 0 < r := half_pos (lag_mem n).1
  let G := fun ω => HeatStart.evolve (X (1+r).toNNReal ω) r x
  refine ⟨_,martingale_condExp G F P,?_⟩
  intro t ht
  have u1 : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  have d : 0 < 1+r-(t:ℝ) := by linarith
  have hx := (h.projection t (1+r-(t:ℝ)) r x t.coe_nonneg d hr).2
  rw [show (t:ℝ)+(1+r-t) = 1+r by ring,Real.toNNReal_coe,
    show 1+r-(t:ℝ)+r = 1+lag n-t by unfold r; ring] at hx
  exact hx.symm

/-- In particular the martingale input survives arbitrary regularized
    schemes, including truncation in space for the marked branch. -/
theorem scheme_poles [F.IsComplete P] [F.IsRightContinuous]
    {L : Local16.ClockRoot.Driver P F a} {c : Scheme a}
    (h : Local16.SchemePath L c γ μ X u) : PoleMeans P F X :=
  poles (Local16.regularized_bounds h (le_refl μ.mass)).1.heat

theorem ordered_poles [F.IsComplete P] [F.IsRightContinuous] {i : Option Stable.Index}
    (h : orderedWeak i γ P F μ X) : PoleMeans P F X := by
  cases i with
  | none =>
    obtain ⟨W,u,w⟩ := h
    exact scheme_poles (L := .white W) (c := .power) (γ := γ) (μ := μ) (u := u) (as_white w)
  | some e =>
    obtain ⟨D,u,w⟩ := h
    exact scheme_poles (L := .marked D) (c := .power) (γ := γ) (μ := μ) (u := u) (as_marked w)

/-- The observed state at any deterministic time has the original
    starting mass as first moment on the original kernel. -/
theorem mass_map (h : RegularizedBounds.Heat P F μ X u)
    (ini : ∀ᵐ ω ∂P, X 0 ω = μ) (ad : Adapted F X) (t : ℝ≥0)
    {Q : Measure FM} (law : P.map (X t) = Q) :
    Integrable (fun ν : FM => (ν.mass:ℝ)) Q ∧
    (∫ ν, (ν.mass:ℝ) ∂Q) = (μ.mass:ℝ) := by
  have mm : Measurable (fun ν : FM => (ν.mass:ℝ)) :=
    Unified.Clock.measurable_mass
  have mx := (ad t).mono (F.le _) le_rfl
  rw [← law,integrable_map_measure mm.aestronglyMeasurable mx.aemeasurable,
    integral_map mx.aemeasurable mm.aestronglyMeasurable]
  refine ⟨h.martingale.integrable t,?_⟩
  have hm := h.martingale.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le)
    MeasurableSet.univ
  rw [Measure.restrict_univ] at hm
  refine hm.symm.trans ?_
  have e : RegularizedBounds.mass X 0 =ᵐ[P] fun _ => (μ.mass:ℝ) := by
    filter_upwards [ini] with ω hω
    simp only [RegularizedBounds.mass,hω]
  rw [integral_congr_ae e,integral_const,probReal_univ,one_smul]

end SHEUnified.Group12.Original
end

#check SHEUnified.Group12.Original.as_white
#print axioms SHEUnified.Group12.Original.as_white
#check SHEUnified.Group12.Original.as_marked
#print axioms SHEUnified.Group12.Original.as_marked
#check SHEUnified.Group12.Original.white_heat
#print axioms SHEUnified.Group12.Original.white_heat
#check SHEUnified.Group12.Original.marked_heat
#print axioms SHEUnified.Group12.Original.marked_heat
#check SHEUnified.Group12.Original.poles
#print axioms SHEUnified.Group12.Original.poles
#check SHEUnified.Group12.Original.scheme_poles
#print axioms SHEUnified.Group12.Original.scheme_poles
#check SHEUnified.Group12.Original.ordered_poles
#print axioms SHEUnified.Group12.Original.ordered_poles
#check SHEUnified.Group12.Original.mass_map
#print axioms SHEUnified.Group12.Original.mass_map
