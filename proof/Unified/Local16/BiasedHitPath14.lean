import Unified.Local16.BiasedHitSequence14

/- Ordinary F and Δ on the original same-driver regularized paths. This
   translates the paper error hypothesis in both directions without a
   separate selected family of terminal kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {N : ℕ} {v : Fin N → ℝ≥0} {H : Fin N → Set Ω} {T : ℝ≥0} {J : Set ℝ}
    {ζ τ C err d : ℝ}


def pathF (P : Measure Ω) (U : Paths.Process Ω) (t : ℝ≥0) (J : Set ℝ) (ζ : ℝ) : ℝ :=
  ∫ ω, Real.exp (-((U t ω : Measure ℝ).real J) / ζ) ∂P

/-- This is the ordinary two-start short-Laplace inequality on J/ζ.
    Both starts and their common physical input have the prescribed law. -/
def pathError (D : ClockRoot.Driver P F α) (b : Strong.Fixed α)
    (γ : ℝ) (t : ℝ≥0) (J : Set ℝ) (ζ C e : ℝ) : Prop :=
  ∀ (l inc : FiniteMeasure ℝ) (U V : Paths.Process Ω) (p q : Paths.Field Ω),
    SchemePath D b.scheme γ l U p → SchemePath D b.scheme γ (l+inc) V q →
    let Δ := pathF P U t J ζ - pathF P V t J ζ
    0 ≤ Δ ∧ Δ ≤ pathF P U t J ζ *
      (C * (t:ℝ)^(-massPower α γ) * inc.toMeasure.real univ + e)

theorem pathF_eq (hY : SchemePath D b.scheme γ ν Y w)
    (hX : SchemePath D b.scheme γ μ X u)
    (t : ℝ≥0) (hJ : MeasurableSet J) (ζ : ℝ) :
    pathF P X t J ζ = Laplace30.value (ordinary (b:=b) hY t) (laplaceFunction J ζ) μ := by
  obtain ⟨U,p,hU,hmap⟩ := (ordinary_actual (b:=b) hY).realization μ
  have hm := ((Strong.path_equation hX).2.1.adapted t).mono (F.le t) le_rfl
  have he : P.map (X t) = P.map (U t) :=
    Measure.map_congr ((Strong.pathwise_unique (b:=b) hX hU).mono fun _ h => h.1 t)
  have hp : Laplace30.payoff (laplaceFunction J ζ) = stateLaplace J ζ :=
    funext fun μ => (stateLaplace_eq_payoff J hJ ζ μ).symm
  rw [Laplace30.value,← hmap,← he,hp,
    integral_map hm.aemeasurable (stateLaplace_meas hJ ζ).aestronglyMeasurable]
  rfl

theorem laplace_test (hJ : MeasurableSet J) (hζ : 0 < ζ) :
    Laplace30.Test (laplaceFunction J ζ) ζ⁻¹ := by
  have h := inv_nonneg.mpr hζ.le
  refine ⟨measurable_const.indicator hJ,fun x => indicator_nonneg (fun _ _ => h) x,?_⟩
  intro x
  by_cases hx : x ∈ J <;> simp [laplaceFunction,hx,h]

theorem pathError_iff (hY : SchemePath D b.scheme γ ν Y w)
    (t : ℝ≥0) (hJ : MeasurableSet J) (hζ : 0 < ζ) :
    pathError D b γ t J ζ C err ↔
      Hit27.ShortError (ordinary (b:=b) hY t) (laplaceFunction J ζ) (t:ℝ)
        (massPower α γ) C err := by
  have hA := ordinary_actual (b:=b) hY
  constructor
  · intro he l inc
    obtain ⟨U,p,hU,_⟩ := hA.realization l
    obtain ⟨V,q,hV,_⟩ := hA.realization (l+inc)
    have h := (he l inc U V p q hU hV).2
    rw [pathF_eq (b:=b) hY hU t hJ ζ,pathF_eq (b:=b) hY hV t hJ ζ] at h
    exact h
  · intro hs l inc U V p q hU hV
    dsimp only
    rw [pathF_eq (b:=b) hY hU t hJ ζ,pathF_eq (b:=b) hY hV t hJ ζ]
    refine ⟨sub_nonneg.mpr (hA.decreasing t _ _ (laplace_test hJ hζ) l (l+inc) ?_),hs l inc⟩
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl

#print axioms pathF_eq
#print axioms laplace_test
#print axioms pathError_iff
end SHEG14.FirstHit.BallGrid
