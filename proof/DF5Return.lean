import CriticalBridge
import ZoomTransition
import Unified.Theory15.UniformOrbit
import Actual.FullSolution

/-! Identification at δ₀.  The witness's universe and the spectral
    transition kernel's universe are independent.  Only the Dirac probe
    consequence of the spectral theorem is used. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

open SHEClosed.Actual.Regularity

universe w z

def point : FiniteMeasure ℝ := ⟨Measure.dirac 0,inferInstance⟩

theorem point_ne : point ≠ 0 := by
  intro he
  have e : Measure.dirac (0 : ℝ) = 0 := congrArg (fun μ : FiniteMeasure ℝ => μ.toMeasure) he
  simpa using congrArg (fun m : Measure ℝ => m univ) e

def probe (ν : FiniteMeasure ℝ) := returnTest (∫ y, heatKernel 1 y ∂(ν : Measure ℝ))

def ProbeBounds (K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) (k σ : ℝ) : Prop :=
  ∃ d D : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    d * h^σ ≤ unitQ K k h probe point ∧ unitQ K k h probe point ≤ D * h^σ

def PhysicalRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (k ρ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    let z := ∫ w, returnTest (h ^ (-k) * HeatStart.evolve (X (1-h).toNNReal w) h 0) ∂P
    c * h^ρ ≤ z ∧ z ≤ C * h^ρ

def WhiteReturn (γ ρ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {W : WhiteNoise Q G} {A : Paths.Process S} {u : Paths.Field S},
    Gaussian.WeakSolution W γ point A u → PhysicalRate Q A (SHEClosed.Joint.scaling 2 γ) ρ

def JumpReturn (a : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {D : Stable.MarkedPRM a Q G} {A : Paths.Process S} {u : Paths.Field S},
    Stable.LocalWeakSolution D γ point A u → PhysicalRate Q A (SHEClosed.Joint.scaling a.val γ) ρ

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω} {α γ ρ σ : ℝ}
    {K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)}

theorem probe_eq (K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) (k h : ℝ) :
    unitQ K k h probe point =
      ∫ ν, returnTest (∫ y, heatKernel 1 y ∂zoomAtZero ν h k) ∂K (1-h).toNNReal point := by
  simp only [unitQ,probe,focus,zoomState,FiniteMeasure.toMeasure_mk,zoomLaw,zoomAtZero,sub_zero]

theorem identify_from_law (path : Paths.PathData P F α point X u)
    (law : ∀ t, P.map (X t) = K t point)
    (ret : PhysicalRate P X (SHEClosed.Joint.scaling α γ) ρ)
    (spec : ProbeBounds K (SHEClosed.Joint.scaling α γ) σ) : ρ = σ := by
  obtain ⟨c,C,hc,hret⟩ := ret
  obtain ⟨d,D,hd,hspec⟩ := spec
  refine returnIdentification (γ := γ) (C := C) (D := D) path hc hd
    (fun h => K (1-h).toNNReal point) (Eventually.of_forall fun h => law _) hret ?_
  have near : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,near] with h ph hh
  simpa only [probe_eq] using hspec h ph hh.le

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_witness_identification {W : WhiteNoise P F}
    (hg : 1/2 ≤ γ ∧ γ < 1) (sol : Gaussian.WeakSolution W γ point X u)
    (ret : PhysicalRate P X (SHEClosed.Joint.scaling 2 γ) ρ)
    (spec : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ) :
    ρ = σ := by
  have hs := (gaussian_iff point_ne).mpr sol
  rw [← Theory15.white_universe.{w,z} hg] at spec
  exact identify_from_law (γ := γ) hs.paths (Shift.white_from_state (Shift.white_start_iff.mp hs).2) ret spec

theorem jump_witness_identification {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hg : 1/a.val ≤ γ ∧ γ < 1) (sol : Stable.LocalWeakSolution D γ point X u)
    (ret : PhysicalRate P X (SHEClosed.Joint.scaling a.val γ) ρ)
    (spec : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ) :
    ρ = σ := by
  have hs := (stable_iff point_ne).mpr sol
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  exact identify_from_law (γ := γ) hs.paths (Shift.jump_from_state (Shift.jump_start_iff.mp hs).2) ret spec

theorem white_return_identification (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : WhiteReturn.{w} γ ρ)
    (spec : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ) :
    ρ = σ := by
  obtain ⟨S,mS,Q,p,G,r,c,W,A,v,sol⟩ :=
    Local17.Physical.white_exists_all.{w} hg point point_ne
  exact white_witness_identification hg sol.weakSolution (ret sol.weakSolution) spec

theorem jump_return_identification (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{w} a γ ρ)
    (spec : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ) :
    ρ = σ := by
  obtain ⟨S,mS,Q,p,G,r,c,D,A,v,sol⟩ :=
    Local17.Physical.jump_exists_all.{w} (a := a) hg point point_ne
  exact jump_witness_identification hg sol.weakSolution (ret sol.weakSolution) spec

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.point_ne
#print axioms CriticalGeometry.DF5.point_ne
#check @CriticalGeometry.DF5.ProbeBounds
#print axioms CriticalGeometry.DF5.ProbeBounds
#check @CriticalGeometry.DF5.PhysicalRate
#print axioms CriticalGeometry.DF5.PhysicalRate
#check @CriticalGeometry.DF5.WhiteReturn
#print axioms CriticalGeometry.DF5.WhiteReturn
#check @CriticalGeometry.DF5.JumpReturn
#print axioms CriticalGeometry.DF5.JumpReturn
#check @CriticalGeometry.DF5.probe_eq
#print axioms CriticalGeometry.DF5.probe_eq
#check @CriticalGeometry.DF5.identify_from_law
#print axioms CriticalGeometry.DF5.identify_from_law
#check @CriticalGeometry.DF5.white_witness_identification
#print axioms CriticalGeometry.DF5.white_witness_identification
#check @CriticalGeometry.DF5.jump_witness_identification
#print axioms CriticalGeometry.DF5.jump_witness_identification
#check @CriticalGeometry.DF5.white_return_identification
#print axioms CriticalGeometry.DF5.white_return_identification
#check @CriticalGeometry.DF5.jump_return_identification
#print axioms CriticalGeometry.DF5.jump_return_identification
