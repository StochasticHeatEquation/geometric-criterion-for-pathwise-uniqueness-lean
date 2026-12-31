import Box14
import StoppedShapeCertificateTime
import Unified.DotTakeover.HeatAdapterC5
import Unified.DotTakeover.CertificateNoiseInserted14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.CertificateNoise14
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

theorem inserted_value (hh : 0 < h) (x : ℝ) (m : FiniteMeasure ℝ) :
    P.test AA (∫ r, P.weight h x r ∂(m : Measure ℝ))
      (normalized (P.weight h x) (P.coordT h x) (m : Measure ℝ)) =
      temporalV P.x₀ P.β P.c h P.k x s j₀ w b₀ m := by
  have e := (P.certificate_values m hh x s j₀ w b₀ f hj).2.1
  let q := P.stateAt m h x hh
  change P.test AA q.z q.n = _ at e
  change P.test AA q.z _ = _
  refine Eq.trans ?_ e
  by_cases hz : 0 < q.z
  · have hn : q.n = normalized (P.weight h x) (P.coordT h x) (m : Measure ℝ) := if_pos hz
    rw [hn]
  · rw [le_antisymm (le_of_not_gt hz) q.nz,(P.zero AA _).2.1,(P.zero AA _).2.1]

omit [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ] in
theorem pre_left (p : Unified.Paths.WeakData μ F α ν X u) (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ v ∂stopped μ σ,
       (preState X v : Measure ℝ) = ac (leftField u v) := by
  apply Eventually.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [p.leftDensity] with v hv
  simpa only [preState,ac,leftField,Unified.Paths.densityMeasure,ENNReal.ofReal_coe_nnreal] using hv

include ha in
theorem temporal_heat (S : PowerData μ F γ ν X u)
    (hh : a ≤ h) (x : ℝ) (i : ℕ) (T : ℝ≥0) (q : Polynomial ℝ) (r : Fin 4) :
    let κ := stopped μ (shapeStop X u a (alpha S*γ) (i+1) T T)
    Unified.NGL.physicalHeat X u (Bsharp P.x₀ P.β q) r P.c h P.k x =ᵐ[κ]
    Unified.NGL.densityHeat X u (Bsharp P.x₀ P.β q) r P.c h P.k x := by
  intro κ
  by_cases nz : ν = 0
  · have init := (branchPath S).initial
    rw [nz] at init
    have e : κ = 0 := (immediate (u:=u) (A:=a) (j:=alpha S*γ) (Nat.succ_pos i) T T init).2
    rw [e]
    simp [Filter.EventuallyEq]
  cases S with
  | gaussian W H =>
    exact Unified.NGL.physicalHeat_density ((SHEClosed.Actual.Regularity.gaussian_iff nz).mpr H)
      _ (ha.trans_le hh) P.c P.k x _ _
  | stable d N H =>
    exact Unified.DotTakeover.StableFinal.physicalHeat_density
      ((SHEClosed.Actual.Regularity.stable_iff nz).mpr H) _ (ha.trans_le hh) P.c P.k x _ _
