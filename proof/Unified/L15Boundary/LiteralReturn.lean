import Unified.L15Boundary.Dimension

/-! Witnesses for the exact existential return estimate in the definition of
a return exponent. This module uses no additional spectral inputs. -/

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

/-- The existential definition. The same origin, solution, constants and
scale threshold serve every real mesh 0 < h ≤ h₀. -/
def SomeReturn (α γ ρ : ℝ) : Prop :=
  ∃ (S : Type v) (m : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
    (G : Filtration ℝ≥0 m) (_ : G.IsRightContinuous) (_ : G.IsComplete Q)
    (Y : Paths.Process S) (z : Paths.Field S),
      Power Q G α γ origin Y z ∧
      ∃ c C h₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧
        ∀ h : ℝ, 0 < h → h ≤ h₀ →
          let y := ∫ w, returnTest (h ^ (-scaling α γ) *
            HeatStart.evolve (Y (1-h).toNNReal w) h 0) ∂Q
          c * h^ρ ≤ y ∧ y ≤ C * h^ρ

/-- The law contains actual solutions, including one starting from δ₀. -/
theorem power_from_origin (law : Local17.Physical.actualLaw.{v} K α γ) :
    ∃ (S : Type v) (m : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 m) (_ : G.IsRightContinuous) (_ : G.IsComplete Q)
      (Y : Paths.Process S) (z : Paths.Field S), Power Q G α γ origin Y z := by
  rcases law with ⟨_,rfl,rfl,ex⟩ | ⟨a,_,rfl,rfl,ex⟩
  · obtain ⟨S,m,Q,ip,G,rc,fc,W,Y,z,h⟩ := ex origin origin_ne
    exact ⟨S,m,Q,ip,G,rc,fc,Y,z,Or.inl ⟨W,rfl,h.weakSolution⟩⟩
  · obtain ⟨S,m,Q,ip,G,rc,fc,N,Y,z,h⟩ := ex origin origin_ne
    exact ⟨S,m,Q,ip,G,rc,fc,Y,z,Or.inr ⟨a,N,rfl,h.weakSolution⟩⟩

theorem some_return (law : Local17.Physical.actualLaw.{v} K α γ)
    (ret : ReturnExponent.{v} α γ ρ) : SomeReturn.{v} α γ ρ := by
  obtain ⟨S,m,Q,ip,G,rc,fc,Y,z,sol⟩ := power_from_origin law
  obtain ⟨c,C,hc,_,estimate⟩ := ret
  have e := estimate sol 1 zero_lt_one le_rfl
  have ord : c ≤ C := by
    simpa only [Real.one_rpow,mul_one] using e.1.trans e.2
  exact ⟨S,m,Q,ip,G,rc,fc,Y,z,sol,c,C,1/2,hc,ord,by norm_num,by norm_num,
    fun h hh hs => estimate sol h hh (hs.trans (by norm_num))⟩

/-- Return and local Hausdorff dimension use exactly the same exponent. -/
theorem literal_dimension (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Spectrum K (scaling α γ) ρ Φ) :
    ρ ∈ Ioo (0:ℝ) (1/2) ∧ SomeReturn.{v} α γ ρ ∧ BoundaryExponent.{v} α γ ρ := by
  obtain ⟨hp,hu,_,_,ret,bd⟩ := dimension_of_spectrum law sp
  exact ⟨⟨hp,hu⟩,some_return law ret,bd⟩

end SHEUnified.BoundaryFive
