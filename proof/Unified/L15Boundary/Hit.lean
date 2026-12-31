import Unified.Theory14.WeakBoundaryHitUpper
import SHEUnified.K4.TwoCenterMoment
import DriverDimension

/-! Original uniform hit estimate and the return observable.
The only inequalities used in the hit estimate are H ≤ D V and Q_b V ≤ A b^ρ V. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

/-- The original weak equation. No transition kernel is supplied by the solution. -/
def Power (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (α γ : ℝ) (μ : FM)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  (∃ W : WhiteNoise P F, α = 2 ∧ Gaussian.WeakSolution W γ μ X u) ∨
  (∃ (d : Stable.Index) (N : Stable.MarkedPRM d P F),
    α = d.val ∧ Stable.LocalWeakSolution N γ μ X u)

theorem power_kernel (law : Local17.Physical.actualLaw.{v} K α γ)
    (sol : Power P F α γ μ X u) : BoundarySolution P F K α γ μ X u := by
  rcases law with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · rcases sol with ⟨W,_,h⟩ | ⟨d,N,e,h⟩
    · exact Or.inl ⟨W,h,rfl,rfl⟩
    · exact (d.property.2.ne e.symm).elim
  · rcases sol with ⟨W,e,h⟩ | ⟨d,N,e,h⟩
    · exact (a.property.2.ne e).elim
    · have hda : a = d := Subtype.ext e
      subst d
      exact Or.inr ⟨a,N,h,rfl,rfl⟩

theorem law_of_range (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) :
    ∃ K : Law, Local17.Physical.actualLaw.{v} K α γ := by
  rcases ha'.eq_or_lt with e | e
  · subst α
    exact ⟨_,Local17.Physical.white_actual_law.{v} ⟨hg,hg'⟩⟩
  · exact ⟨_,Local17.Physical.jump_actual_law.{v}
      (a := (⟨α,ha,e⟩ : Stable.Index)) ⟨hg,hg'⟩⟩

/-- The bound and the exact kernel identity hold for every continuous version. -/
theorem version_hit (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (dom : ∀ ν, unitHit K ν ≤ D * wide 128 ν)
    (spec : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b (wide 128) ν ≤ A * b^ρ * wide 128 ν)
    (z : Ω → ℝ → ℝ≥0) (hz : ∀ᵐ w ∂P, Continuous (z w) ∧
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (z w))
    (x r : ℝ) (hr : 0 < r) (le : r ≤ Real.sqrt T) :
    let p := P.real {w | (frontier {y | (z w y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty}
    p = unitQ K (scaling α γ) (r^2/T) (unitHit K) (focus T (scaling α γ) x μ) ∧
    p ≤ boundaryCost μ (scaling α γ) T ρ A D * r^(2*ρ) := by
  have same : P.real {w | (frontier {y | (z w y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} =
      P.real (ballHit (canonicalBoundary X T) x r) := by
    apply measureReal_congr
    filter_upwards [hz] with w hw
    have e : z w = ⇑(Shift.recoveredProfile (X T.toNNReal w)) :=
      Paths.density_unique hw.1 (Shift.recoveredProfile _).continuous
        (hw.2.symm.trans (Shift.recover_spec ⟨z w,hw⟩))
    simp only [ballHit, canonicalBoundary, mem_ofPred_eq, e]
  exact ⟨same.trans (weak_boundary_hit_scaling sol hm ht x r hr le),
    same.trans_le (weak_ball_bound sol hm ht ha hd dom spec x r hr le)⟩

/-- The constant precedes the probability space, noise, solution, version, x and r. -/
theorem boundary_hit (law : Local17.Physical.actualLaw.{v} K α γ)
    (hm : μ ≠ 0) (ht : 0 < T) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (dom : ∀ ν, unitHit K ν ≤ D * wide 128 ν)
    (spec : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b (wide 128) ν ≤ A * b^ρ * wide 128 ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {X : Paths.Process Ω} {u : Paths.Field Ω}, Power P F α γ μ X u →
      ∀ z : Ω → ℝ → ℝ≥0, (∀ᵐ w ∂P, Continuous (z w) ∧
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (z w)) →
      ∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
        P.real {w | (frontier {y | (z w y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
          C * r^(2*ρ) := by
  let C := boundaryCost μ (scaling α γ) T ρ A D
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Ω m P ip F fr fc X u h z hz x r hr le
  exact (version_hit (power_kernel law h) hm ht ha hd dom spec z hz x r hr le).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))

def origin : FM := ⟨Measure.dirac (0 : ℝ), inferInstance⟩

theorem origin_ne : origin ≠ 0 := by
  intro e
  have f := congrArg (fun ν : FM => (ν : Measure ℝ) univ) e
  simp [origin] at f

def observable (ν : FM) := returnTest (heatMoment ν 1)

/-- Exact return identity from the atom at zero, including h = 1. -/
theorem return_read (sol : BoundarySolution P F K α γ origin X u)
    {h : ℝ} (hh : 0 < h) :
    (∫ w, returnTest (h ^ (-scaling α γ) *
      HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P) =
        unitQ K (scaling α γ) h observable origin := by
  have hx := (sol.data origin_ne zero_lt_one).1
  have mobs : Measurable observable := by
    have m₁ := heatMomentMeas (show (0:ℝ) < 1 from zero_lt_one)
    exact m₁.mul (Real.measurable_exp.comp m₁.neg)
  have mz : Measurable (fun ν => observable (focus h (scaling α γ) 0 ν)) :=
    mobs.comp (focusMeas h (scaling α γ) 0)
  rw [unitQ, ← hx.2.1 (1-h).toNNReal, integral_map
    (hx.1.adapted.measurable (i := (1-h).toNNReal)).aemeasurable
    mz.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  change _ = returnTest (heatMoment (zoomState (X (1-h).toNNReal w) h (scaling α γ) 0) 1)
  rw [rawZoomMean _ _ _ hh zero_lt_one, mul_one]

end SHEUnified.BoundaryFive
