import Unified.DotTakeover.L40.Unified
import Unified.Theory11.NoiseVarianceV8_14
import DF5R7Point
import Unified.DotTakeover.DS5FromDetection

/-!
V8 separation-proof.  The only outstanding hypothesis for the strict
implication is detection-proof.  Its law may live in a different universe
from both the Dirac witness and the output coupling.  We also prove the
comparison with every spectral Dirac probe, without positing existence of
a spectral witness.
-/

noncomputable section
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint
open SHEClosed.Actual.Regularity CriticalGeometry
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open SHEUnified.L40
universe w d v z

local notation "FM" => FiniteMeasure ℝ
variable {a : Stable.Index} {γ k ρ σ : ℝ} {μ : FM}

/-- The original detection statement for white noise. -/
def WhiteDetection (γ : ℝ) : Prop :=
  ∀ ρ : ℝ, WhiteExponent.{w} γ ρ → scaling 2 γ + ρ < 1 →
    ∀ μ : FM, μ ≠ 0 → DS5.Detection.WhiteDetection.{d} γ μ

/-- The original detection statement for the full marked Poisson input. -/
def JumpDetection (a : Stable.Index) (γ : ℝ) : Prop :=
  ∀ ρ : ℝ, JumpExponent.{w} a γ ρ → scaling a.val γ + ρ < 1 →
    ∀ μ : FM, μ ≠ 0 → DS5.Detection.MarkDetection.{d} a γ μ

/-- An arbitrary detected law already suffices. No Borel-core assumption. -/
theorem white_pair (h : DS5.Detection.WhiteDetection.{d} γ μ) :
    Couple.WhiteSeparation.{v} γ μ := by
  obtain ⟨S,m,P,ip,F,rc,fc,W,X,u,sol,pos⟩ := h
  exact SHEG14.VarianceLaw.white_variance_v8 sol pos

/-- The equality uses all measurable point-set counts, including unbounded sets. -/
theorem jump_pair (h : DS5.Detection.MarkDetection.{d} a γ μ) :
    Couple.JumpSeparation.{v} a γ μ := by
  obtain ⟨S,m,P,ip,F,rc,fc,N,X,u,sol,pos⟩ := h
  rw [← DS5.Detection.full_count_input N] at pos
  exact SHEG14.VarianceLaw.stable_variance_v8 sol pos

/-- Translate the closed-endpoint heat test on the one specified solution. -/
theorem physical_rate {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} (h : ReturnBounds P X k ρ) :
    DF5.PhysicalRate P X k ρ := by
  obtain ⟨c,C,h₀,hc,_,hp,_,bd⟩ := h
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < h₀ :=
    (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds
  refine ⟨c,C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,small] with t ht hu
  simpa only [returnRead] using bd t ht hu.le

/-- The weak Dirac solution in the return hypothesis has the physical one-time law. -/
theorem white_identification (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{w} γ ρ)
    (probe : DF5.ProbeBounds (Shift.whiteKernel.{z} hg) (scaling 2 γ) σ) :
    ρ = σ := by
  obtain ⟨S,m,P,ip,F,rc,fc,W,X,u,s,b⟩ := ret
  have sol : Gaussian.Solution W γ DF5.point X u := (gaussian_iff DF5.point_ne).mpr s
  have law := Shift.white_from_state (Shift.white_start_iff.mp sol).2
  have common : DF5.WhiteReturn.{w} γ ρ :=
    (Local19.white_iff_dirac.{w,w} hg).mpr
      ((Local19.physical_iff_dirac sol.paths law).mp (physical_rate b))
  exact DF5.white_return_identification hg common probe

theorem jump_identification (hg : 1/a.val ≤ γ ∧ γ < 1) (ret : JumpReturn.{w} a γ ρ)
    (probe : DF5.ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (scaling a.val γ) σ) :
    ρ = σ := by
  obtain ⟨S,m,P,ip,F,rc,fc,N,X,u,s,b⟩ := ret
  have sol : Stable.LocalSolution N γ DF5.point X u := (stable_iff DF5.point_ne).mpr s
  have law := Shift.jump_from_state (Shift.jump_start_iff.mp sol).2
  have common : DF5.JumpReturn.{w} a γ ρ :=
    (Local19.jump_iff_dirac.{w,w} a hg).mpr
      ((Local19.physical_iff_dirac sol.paths law).mp (physical_rate b))
  exact DF5.jump_return_identification a hg common probe

/-- Retain the original comparison clause as a universal statement. Detection
itself already accepts the given common exponent, so it needs no new probe. -/
theorem white (hg : 1/2 ≤ γ ∧ γ < 1) (det : WhiteDetection.{w,d} γ)
    (e : WhiteExponent.{w} γ ρ) (hs : scaling 2 γ + ρ < 1) :
    (∀ σ, DF5.ProbeBounds (Shift.whiteKernel.{z} hg) (scaling 2 γ) σ → ρ = σ) ∧
    ∀ μ : FM, μ ≠ 0 → Couple.WhiteSeparation.{v} γ μ :=
  ⟨fun _ => white_identification hg e.2.2.1, fun ν hn => white_pair (det ρ e hs ν hn)⟩

theorem jump (hg : 1/a.val ≤ γ ∧ γ < 1) (det : JumpDetection.{w,d} a γ)
    (e : JumpExponent.{w} a γ ρ) (hs : scaling a.val γ + ρ < 1) :
    (∀ σ, DF5.ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (scaling a.val γ) σ → ρ = σ) ∧
    ∀ μ : FM, μ ≠ 0 → Couple.JumpSeparation.{v} a γ μ :=
  ⟨fun _ => jump_identification hg e.2.2.1, fun ν hn => jump_pair (det ρ e hs ν hn)⟩

theorem white_separation (hg : 1/2 ≤ γ ∧ γ < 1) (det : WhiteDetection.{w,d} γ) :
    WhiteSeparation.{w} γ :=
  fun _ e hs => (white.{w,d,w,0} hg det e hs).2

theorem jump_separation (hg : 1/a.val ≤ γ ∧ γ < 1) (det : JumpDetection.{w,d} a γ) :
    JumpSeparation.{w} a γ :=
  fun _ e hs => (jump.{w,d,w,0} hg det e hs).2

end SHEUnified.OriginalSeparation
