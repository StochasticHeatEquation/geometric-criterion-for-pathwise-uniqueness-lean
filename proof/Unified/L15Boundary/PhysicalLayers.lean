import L16LayerScope
import G19L15FromCoupling
import G19BoundaryOriginal

/-! Use the same increment in the weak equations for the three drivers,
the moment bounds and the survival estimate. The L16 layer definitions
are the unique copies of the R9 definitions. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open SHEUnified.Group19.Triangle
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2200

def TriangleAt (α γ : ℝ) (ν δ : FM) : Prop :=
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (U Z : Paths.Process S) (u z : Paths.Field S),
    (α = 2 ∧ ∃ W B A : WhiteNoise P F, WhiteOutput W B A γ ν δ U Z u z) ∨
    (∃ a : Stable.Index, α = a.val ∧ ∃ D B A : Stable.MarkedPRM a P F,
      MarkedOutput D B A γ ν δ U Z u z)

/-- Only the test functions from the weak equations occur here. -/
def TestDriver (α γ : ℝ) : Prop :=
  ∀ {S : Type} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (u z : Paths.Field S), Paths.PredictableField F.predictable u →
    Paths.PredictableField F.predictable z →
    (α = 2 → ∀ W B : WhiteNoise P F, whitePair W B →
      ∃ A : WhiteNoise P F, WhiteSubstitution W B A γ u z) ∧
    (∀ a : Stable.Index, α = a.val → ∀ D B : Stable.MarkedPRM a P F, markedPair D B →
      ∃ A : Stable.MarkedPRM a P F, MarkedSubstitution D B A γ u z)

variable {α γ : ℝ} {ν δ : FM}

set_option maxHeartbeats 1500000 in
theorem LayerAt.triangle (h : LayerAt α γ ν δ) (driver : TestDriver α γ) :
    TriangleAt α γ ν δ := by
  obtain ⟨S,m,P,ip,F,fr,fc,U,Z,u,z,alternative⟩ := h
  unfold TestDriver at driver
  refine ⟨S,m,P,ip,F,fr,fc,U,Z,u,z,?_⟩
  rcases alternative with ⟨he,W,B,pair,low,hz,pg,eq⟩ | ⟨a,he,D,B,pair,low,hz,eq⟩
  · obtain ⟨A,t⟩ := (driver (P := P) (F := F) u z low.paths.predictable hz.predictable).1
      he W B pair
    exact Or.inl ⟨he,W,B,A,white_output pair low hz eq t⟩
  · obtain ⟨A,t⟩ := (driver (P := P) (F := F) u z low.paths.predictable hz.predictable).2
      a he D B pair
    exact Or.inr ⟨a,he,D,B,A,marked_output pair low hz eq t⟩

theorem rotation_actual_all (hg : 1/α ≤ γ) : TestDriver α γ :=
  L15Bridge.test_driver hg

theorem all_triangles_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ν δ : FM) : TriangleAt α γ ν δ :=
  L15Bridge.triangle_at ha hg ν δ

/-- In the small window take the original nonzero coupling. The remaining
windows use the same construction with unrestricted increment. -/
theorem strict_triangle_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1 < α*γ) (ν δ : FM) (hn : ν ≠ 0) (hd : δ ≠ 0) :
    TriangleAt α γ ν δ := by
  have layer : LayerAt α γ ν δ := by
    by_cases small : Local17.Physical.moment δ 4 < 1 ∧
        Local17.Physical.moment δ 4 < Local17.Physical.moment ν 4
    · exact strict_layers_actual ha hg strict ν δ hn hd small.1 small.2
    · exact strict_layer_nonzero ha hg.2 strict hn δ
  exact layer.triangle (rotation_actual_all hg.1)

open Unified.Local17.Physical
open Unified.Theory15

theorem strict_original_pairs (i : Option Stable.Index)
    (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (strict : 1 < orderedAlpha i * γ) : boundaryOriginalPairs i γ := by
  intro μ δ hm hd
  obtain ⟨Ω,m,P,pr,F,rc,ic,U,Z,u,z,r⟩ := strict_triangle_actual ha hg strict μ δ hm hd
  cases i with
  | none =>
    rcases r with ⟨_,W,B,A,h⟩ | ⟨a,eq,_⟩
    · exact ⟨Ω,m,P,pr,F,ic,rc,U+Z,U,Z,u+z,u,z,ae_of_all _ fun _ _ => rfl,
        h.paths.predictable,h.paths.leftDensity,A,W,B,h.upper,h.lower,h.pair.1,h.increment⟩
    · exact (a.property.2.ne eq.symm).elim
  | some a =>
    rcases r with ⟨eq,_⟩ | ⟨d,eq,D,B,A,h⟩
    · exact (a.property.2.ne eq).elim
    · have e : a = d := Subtype.ext eq
      subst d
      exact ⟨Ω,m,P,pr,F,ic,rc,U+Z,U,Z,u+z,u,z,ae_of_all _ fun _ _ => rfl,
        h.paths.predictable,h.paths.leftDensity,A,D,B,h.upper,h.lower,h.pair.1,h.increment⟩

theorem strict_layer_survival (i : Option Stable.Index)
    (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (strict : 1 < orderedAlpha i * γ) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b :=
  boundary_local_survival hg hb
    (boundary_windows_from_increments hg (boundary_original_pairs_apply
      (strict_original_pairs i ha hg strict)) hb)

end SHEUnified.BoundaryFive
