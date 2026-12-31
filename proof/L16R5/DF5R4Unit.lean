import L16R5.DF5R4ZoomOcc
import L16R5.DF5R3Deterministic

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
open Unified.Local17
set_option maxHeartbeats 1800000
universe w r z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {j : Driver}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {k h γ ρ σ : ℝ} {x : ℝ} {Φ : FiniteMeasure ℝ → ℝ}


/-- The exact two conclusions consumed from deterministic unit-scale
rigidity. No time shift, rescaling assumption or conditional estimate. -/
def UnitRigid (j : Driver) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  (∀ R : ℝ, 0 < R → ∀ n p, CompactLaw.{w} j γ ρ Φ R n p → 0 ≤ p.1) ∧
    RigiditySequence.{w} j γ ρ Φ

theorem realize_unit (c : Coupled j P F γ μ ν X Y u v) (hh : 0 < h)
    (x ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) (n : ℕ) :
    let k := SHEClosed.Joint.scaling j.order γ
    ∃ p, UnitLaw.{w} j γ ρ Φ (focus 402 k 0 (zoomState μ h k x))
       (focus 402 k 0 (zoomState ν h k x)) n p ∧
      p.1 = expected μ ν Φ k ρ h x (∫ z, future X Y Φ k h x z ∂P) ∧
      (∫ z, band u v γ k h (400*h) x n z ∂P) ≤ slabC k γ * p.2 := by
  let k := SHEClosed.Joint.scaling j.order γ
  let A := Zoom.process (τ₄ h) k x X
  let B := Zoom.process (τ₄ h) k x Y
  let a := Zoom.field (τ₄ h) k x u
  let b := Zoom.field (τ₄ h) k x v
  dsimp only
  rw [scale_twice hh,scale_twice hh]
  refine ⟨(unitDefect P A B (zoomState μ (402*h) k x) (zoomState ν (402*h) k x) k ρ Φ,
    unitOccupation P a b γ n),?_,scale_loss hh k ρ x,scale_occ c hh x n⟩
  exact ⟨Ω,m,P,inferInstance,Zoom.changed F (τ₄_pos hh),inferInstance,inferInstance,
    A,B,a,b,scale_both c hh x,rfl,rfl⟩

theorem deterministic_from_unit (e : UnitRigid.{w} j γ ρ Φ) : Deterministic.{w} j γ ρ Φ := by
  intro L hl n η hη
  let k := SHEClosed.Joint.scaling j.order γ
  obtain ⟨R,hr,move⟩ := box_to_spectral hl k
  have pos := slabC_pos k γ
  obtain ⟨δ,hδ,s⟩ := epsilon_delta (e.2 R hr n) (div_pos hη pos)
  refine ⟨δ,hδ,?_⟩
  intro S mS Q iQ G rg cg μ ν X Y u v c h hh _ x _ hx hy _ hle
  obtain ⟨p,hp,he,hu⟩ := realize_unit c hh x ρ Φ n
  have cp : CompactLaw.{w} j γ ρ Φ R n p := ⟨_,_,move _ hx,move _ hy,hp⟩
  have upper := s p cp (e.1 R hr n p cp) (he.trans_le hle)
  exact hu.trans ((le_div_iff₀' pos).mp upper)

theorem white_unit (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (rigid : UnitRigid.{0} .white γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_deterministic hg ret spec probeB data low (deterministic_from_unit rigid) rate

theorem jump_unit (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (rigid : UnitRigid.{w} (.jump a) γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_deterministic a hg ret spec probeB low (deterministic_from_unit rigid) rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.UnitRigid
#print axioms CriticalGeometry.DF5.UnitRigid
#check @CriticalGeometry.DF5.realize_unit
#print axioms CriticalGeometry.DF5.realize_unit
#check @CriticalGeometry.DF5.deterministic_from_unit
#print axioms CriticalGeometry.DF5.deterministic_from_unit
#check @CriticalGeometry.DF5.white_unit
#print axioms CriticalGeometry.DF5.white_unit
#check @CriticalGeometry.DF5.jump_unit
#print axioms CriticalGeometry.DF5.jump_unit
