import Unified.L15Boundary.BoundaryActual

/-! A single deterministic exponent works on all probability spaces
and at every fixed positive time. The null event may depend on the time. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
open Unified.Theory14
set_option maxHeartbeats 2500000


def rhoOf (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : ℝ :=
  (selectSpectrum ha hg).rho

def dimensionOf (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : ℝ :=
  1 - 2 * rhoOf ha hg

theorem rho_range (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    rhoOf ha hg ∈ Ioo (0:ℝ) (1/2) :=
  (Selected.conclusions.{0} (selectSpectrum ha hg) ha hg).exponent

theorem dimension_range (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    dimensionOf ha hg ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hp,hu⟩ := rho_range ha hg
  unfold dimensionOf
  constructor <;> linarith

theorem exact_return_iff (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    SomeReturn.{v} α γ η ↔ η = rhoOf ha hg := by
  refine ⟨fun h => (selectSpectrum ha hg).equal_return ha hg h,?_⟩
  rintro rfl
  exact (Selected.conclusions.{v} (selectSpectrum ha hg) ha hg).returns

theorem actual_return_boundary (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    SomeReturn.{u} α γ (rhoOf ha hg) ∧
    ReturnExponent.{v} α γ (rhoOf ha hg) ∧
    BoundaryExponent.{v} α γ (rhoOf ha hg) := by
  have out := Selected.conclusions.{v} (selectSpectrum ha hg) ha hg
  exact ⟨(exact_return_iff ha hg).mpr rfl,out.uniformReturn,out.dimension⟩

/-- The original assertion, with the nonzero-start existence and fixed-time
continuity available from the actual physical construction. -/
theorem dimension_original (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ ρ : ℝ, ρ ∈ Ioo (0:ℝ) (1/2) ∧ SomeReturn.{u} α γ ρ ∧
      BoundaryExponent.{v} α γ ρ := by
  have out := Selected.conclusions.{v} (selectSpectrum ha hg) ha hg
  exact ⟨rhoOf ha hg,rho_range ha hg,(exact_return_iff ha hg).mpr rfl,out.dimension⟩

theorem dimension_unique (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃! ρ : ℝ, ρ ∈ Ioo (0:ℝ) (1/2) ∧ SomeReturn.{u} α γ ρ ∧
      BoundaryExponent.{v} α γ ρ := by
  have out := Selected.conclusions.{v} (selectSpectrum ha hg) ha hg
  exact ⟨rhoOf ha hg,⟨rho_range ha hg,(exact_return_iff ha hg).mpr rfl,out.dimension⟩,
    fun _ h => (exact_return_iff ha hg).mp h.2.1⟩

theorem power_exists_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (μ : FM) (hm : μ ≠ 0) :
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
      (X : Paths.Process Ω) (u : Paths.Field Ω), Power P F α γ μ X u := by
  obtain ⟨J,law⟩ := law_of_range.{v} ha.1 ha.2 hg.1 hg.2
  rcases law with ⟨_,rfl,rfl,ex⟩ | ⟨a,_,rfl,rfl,ex⟩
  · obtain ⟨S,m,Q,ip,H,rc,fc,W,Y,z,h⟩ := ex μ hm
    exact ⟨S,m,Q,ip,H,rc,fc,Y,z,Or.inl ⟨W,rfl,h.weakSolution⟩⟩
  · obtain ⟨S,m,Q,ip,H,rc,fc,N,Y,z,h⟩ := ex μ hm
    exact ⟨S,m,Q,ip,H,rc,fc,Y,z,Or.inr ⟨a,N,rfl,h.weakSolution⟩⟩

theorem fixed_time_dimension (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} (hm : μ ≠ 0)
    (sol : Power P F α γ μ X u) (T : ℝ) (ht : 0 < T) :
    ∀ᵐ w ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z →
        ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
          dimH (frontier {y | (z y : ℝ) = 0} ∩ I) =
            ENNReal.ofReal (dimensionOf ha hg) :=
  (Selected.conclusions.{v} (selectSpectrum ha hg) ha hg).dimension hm sol T ht

theorem deterministic_hausdorff (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ D : ℝ, D ∈ Ioo (0:ℝ) 1 ∧
      ∀ μ : FM, μ ≠ 0 →
      (∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
        (X : Paths.Process Ω) (u : Paths.Field Ω), Power P F α γ μ X u) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {X : Paths.Process Ω} {u : Paths.Field Ω}, Power P F α γ μ X u →
        ∀ T : ℝ, 0 < T → LocalDimension P X T D := by
  refine ⟨dimensionOf ha hg,dimension_range ha hg,?_⟩
  intro μ hm
  refine ⟨power_exists_actual ha hg μ hm,?_⟩
  intro Ω m P ip F rc fc X u sol T ht
  exact fixed_time_dimension ha hg hm sol T ht

end SHEUnified.BoundaryFive
