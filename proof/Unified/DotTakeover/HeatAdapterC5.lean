import Unified.DotTakeover.HeatAdapterC4
import StoppedShapeValueAdapter
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09 (weightedMass leftField preState)
set_option maxHeartbeats 1800000
variable (P : Gen.Par)

/-- Literal original four Bsharp temporal heat terms, with actual finite
left state and actual left density. Uses the verified A transform bridge,
not a supplied equality of the two transforms. HF remains a separate
space primitive. -/
theorem physical_densityHeat_Bsharp_C
    (s j w b₀ f : Polynomial ℝ) (hj : j.eval 0 = 0)
    (h x : ℝ) (ρ : ℝ → ℝ) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω) (v : Ω × ℝ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hu : leftField u v = ρ) (hv : (preState X v : Measure ℝ) = ac ρ)
    (hz : 0 < P.q1 ρ x h) :
    P.physical (suiteOf s j w b₀ f hj) (P.q1 ρ x h) (P.q2 ρ x h) (P.q3 ρ x h)
      (∫ y, deriv (deriv (P.weight h x)) y ∂ac ρ)
      (∫ y, deriv (deriv (fun y => P.weight h x y * Unified.Theory08.g (P.coordT h x y))) y ∂ac ρ)
      (P.totalLap ρ x h) =
    Unified.NGL.densityHeat X u (Bsharp P.x₀ P.β s) 0 P.c h P.k x v +
    Unified.NGL.densityHeat X u (Bsharp P.x₀ P.β j) 2 P.c h P.k x v +
    Unified.NGL.densityHeat X u (Bsharp P.x₀ P.β w) 1 P.c h P.k x v -
    Unified.NGL.densityHeat X u (Bsharp P.x₀ P.β b₀) 3 P.c h P.k x v := by
  rw [P.physical_densityHeat_C (suiteOf s j w b₀ f hj) h x ρ X u v hh hr hp hu hv hz]
  have e (q : Polynomial ℝ) (i : Fin 4) :=
    P.densityHeat_congr_positive_C h x ρ X u v hh hr hp hu hv hz
      (P.sharp (fun z => q.eval z)) (Bsharp P.x₀ P.β q) (fun z hz' => P.positive_sharp_eq q hz') i
  change Unified.NGL.densityHeat X u (P.sharp (fun z => s.eval z)) 0 P.c h P.k x v +
    Unified.NGL.densityHeat X u (P.sharp (fun z => j.eval z)) 2 P.c h P.k x v +
    Unified.NGL.densityHeat X u (P.sharp (fun z => w.eval z)) 1 P.c h P.k x v -
    Unified.NGL.densityHeat X u (P.sharp (fun z => b₀.eval z)) 3 P.c h P.k x v = _
  rw [e s 0,e j 2,e w 1,e b₀ 3]

#check physical_densityHeat_Bsharp_C
#print axioms physical_densityHeat_Bsharp_C
end Gen.Par
