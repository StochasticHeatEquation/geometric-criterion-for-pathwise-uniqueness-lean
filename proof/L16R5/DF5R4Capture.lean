import L16R5.DF5R4Unit
import L16R5.DF5R4Band
import DF5R4PairLaw

/-! The deterministic pair restart used by the physical critical estimates.
Only the countable laws of the two state evaluations together are consumed.
No conditional spatial occupancy or sign assumption is used here. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
set_option maxHeartbeats 1200000

universe w r z
variable {γ b ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem white_capture (mΦ : Measurable Φ)
    (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ) :
    PairRestart.{0,w} .white γ b σ Φ := by
  intro L hl n
  let k := SHEClosed.Joint.scaling 2 γ
  refine ⟨n,slabC k γ,slabC_pos _ _,?_⟩
  intro S mS Q iQ G rg cg μ ν X Y u v c h hh _ l hl' x
  obtain ⟨W,hx,hy⟩ := c
  let t := baseTime l h
  have z := white_rational_start t hx hy
  have e₁ := rational_affinity.{0} hx.paths hy.paths (gaussianMassVariation hx.weakSolution).1
    (gaussianMassVariation hy.weakSolution).1 mΦ dom hh hl' k σ x
  have e₂ := rational_band.{0} hx.paths hy.paths hh hl' γ k x n
  filter_upwards [z,e₁,e₂] with ω hw ha hb
  intro inside
  obtain ⟨T,mT,N,iN,H,rH,cH,U,A,B,f,g,ax,ay,law⟩ := hw
  have i₁ : inBox L (zoomState (X t ω) h k x) := inside.1
  have i₂ : inBox L (zoomState (Y t ω) h k x) := inside.2
  have fx := Shift.white_start_iff.mpr ⟨nonzero_in_box hl i₁,ax⟩
  have fy := Shift.white_start_iff.mpr ⟨nonzero_in_box hl i₂,ay⟩
  have h₁ := (ha fx.paths.weakData fy.paths.weakData law).2
  have h₂ := hb fx.paths fy.paths law
  have pair : Coupled .white N H γ (X t ω) (Y t ω) A B f g := ⟨U,fx,fy⟩
  obtain ⟨p,hp,he,hu⟩ := realize_unit pair hh x σ Φ n
  exact ⟨p,hp,he.trans h₁.symm,h₂.trans_le hu⟩

theorem jump_capture (a : Stable.Index) (mΦ : Measurable Φ)
    (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ) :
    PairRestart.{w,w} (.jump a) γ b σ Φ := by
  intro L hl n
  let k := SHEClosed.Joint.scaling a.val γ
  refine ⟨n,slabC k γ,slabC_pos _ _,?_⟩
  intro S mS Q iQ G rg cg μ ν X Y u v c h hh _ l hl' x
  obtain ⟨D,hx,hy⟩ := c
  let t := baseTime l h
  have z := jump_rational_start t hx hy
  have e₁ := rational_affinity.{w} hx.paths hy.paths (stableMassVariation hx.weakSolution).1
    (stableMassVariation hy.weakSolution).1 mΦ dom hh hl' k σ x
  have e₂ := rational_band.{w} hx.paths hy.paths hh hl' γ k x n
  filter_upwards [z,e₁,e₂] with ω hw ha hb
  intro inside
  obtain ⟨T,mT,N,iN,H,rH,cH,U,A,B,f,g,ax,ay,law⟩ := hw
  have i₁ : inBox L (zoomState (X t ω) h k x) := inside.1
  have i₂ : inBox L (zoomState (Y t ω) h k x) := inside.2
  have fx := Shift.jump_start_iff.mpr ⟨nonzero_in_box hl i₁,ax⟩
  have fy := Shift.jump_start_iff.mpr ⟨nonzero_in_box hl i₂,ay⟩
  have h₁ := (ha fx.paths.weakData fy.paths.weakData law).2
  have h₂ := hb fx.paths fy.paths law
  have pair : Coupled (.jump a) N H γ (X t ω) (Y t ω) A B f g := ⟨U,fx,fy⟩
  obtain ⟨p,hp,he,hu⟩ := realize_unit pair hh x σ Φ n
  exact ⟨p,hp,he.trans h₁.symm,h₂.trans_le hu⟩

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_capture
#print axioms CriticalGeometry.DF5.white_capture
#check @CriticalGeometry.DF5.jump_capture
#print axioms CriticalGeometry.DF5.jump_capture
