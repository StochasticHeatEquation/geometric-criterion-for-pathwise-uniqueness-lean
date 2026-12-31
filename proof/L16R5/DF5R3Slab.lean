import DF5R3Readings
import L16R5.DF5Physical

/-! Reduction to physical slabs with deterministic starts. Neither a
conditional occupation bound nor an assumed joint restart is a premise.
A deterministic uniform estimate on the common-driver solutions remains. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode Lifting CriticalGeometry CriticalGeometry.DF5
universe w
variable {γ b σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem nonzero_in_box {μ : FiniteMeasure ℝ} {L h k x : ℝ} (hl : 0 < L)
    (inside : inBox L (zoomState μ h k x)) : μ ≠ 0 := by
  rintro rfl
  have h₀ : zoomState 0 h k x = 0 := by
    apply Subtype.ext
    change zoomLaw (0 : Measure ℝ) h k x = 0
    simp [zoomLaw]
  have i := inside.1
  rw [h₀] at i
  change 1/L ≤ (∫ y, heatKernel 1 y ∂(0 : Measure ℝ)) at i
  rw [integral_zero_measure] at i
  exact (one_div_pos.mpr hl).not_ge i

def Deterministic (j : CriticalGeometry.DF5.Driver) (γ σ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
      Coupled j Q G γ μ ν X Y u v →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x : ℝ, let k := SHEClosed.Joint.scaling j.order γ;
        inBox L (zoomState μ h k x) → inBox L (zoomState ν h k x) →
        Integrable (future X Y Φ k h x) Q →
        expected μ ν Φ k σ h x (∫ z, future X Y Φ k h x z ∂Q) ≤ δ →
        (∫ z, band u v γ k h (400*h) x n z ∂Q) ≤ η

theorem white_rigid (mΦ : Measurable Φ)
    (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (det : Deterministic.{0} .white γ σ Φ) :
    UniformRigid.{w} .white γ b σ Φ := by
  intro L hl n η heta
  obtain ⟨δ,pδ,r⟩ := det L hl n η heta
  refine ⟨δ,pδ,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu s hs x
  obtain ⟨W,hx,hy⟩ := c
  let t := baseTime s h
  let τ := fun _ : S => t
  let ht : IsStoppingTime G (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const G t
  let V := Shift.randomWhite W ht
  let k := SHEClosed.Joint.scaling 2 γ
  have ax := (Shift.white_of_solution hx).restart ht
  have ay := (Shift.white_of_solution hy).restart ht
  obtain ⟨K,hK,hc,_,good⟩ := paired_white_restart t hx hy
  letI : IsMarkovKernel K := hK
  have hz : Measurable (pack (cutPath s h X) (cutPath s h Y) (cutField s h u)
      (cutField s h v) (allWhite V)) :=
    (meas_full ax.paths (white_local ax) (meas_allWhite V)).prodMk
      (meas_full ay.paths (white_local ay) (meas_allWhite V))
  have tests := readings hx.paths hy.paths (gaussianMassVariation hx.weakSolution).1
    (gaussianMassVariation hy.weakSolution).1 mΦ dom hh hs γ k σ x n hz hc
    (G:=Shift.filtration ht) ax.paths.predictable (white_local ax)
    ay.paths.predictable (white_local ay)
  filter_upwards [good,tests] with ω hω htest
  intro inside loss
  obtain ⟨U,X',Y',p,q,e,_⟩ := hω
  let R := duoLaw (whiteDuo V (cutField s h u) (cutField s h v)) (Mark.see (G t)) Q (Mark.see (G t) ω)
  have h₁ : inBox L (zoomState (X t ω) h k x) := inside.1
  have h₂ : inBox L (zoomState (Y t ω) h k x) := inside.2
  have fx := Shift.white_start_iff.mpr ⟨nonzero_in_box hl h₁,p⟩
  have fy := Shift.white_start_iff.mpr ⟨nonzero_in_box hl h₂,q⟩
  obtain ⟨i,eq,beq⟩ := read_on_fibre (M:=law₂ R) (G:=filt₂ R)
    (X':=X') (Y':=Y') (u':=leftField R) (v':=rightField R) (g:=allWhite U) mΦ hh htest
    p.1.paths.predictable (white_local p.1) q.1.paths.predictable (white_local q.1)
    ((meas_full p.1.paths (white_local p.1) (meas_allWhite U)).prodMk
      (meas_full q.1.paths (white_local q.1) (meas_allWhite U))) e
  exact beq.trans_le (r (Q:=law₂ R) (G:=filt₂ R) (μ:=X t ω) (ν:=Y t ω)
    (X:=X') (Y:=Y') (u:=leftField R) (v:=rightField R) ⟨U,fx,fy⟩ h hh hu x h₁ h₂ i (eq.symm.trans_le loss))

theorem jump_rigid (a : Stable.Index) (mΦ : Measurable Φ)
    (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (det : Deterministic.{w} (.jump a) γ σ Φ) :
    UniformRigid.{w} (.jump a) γ b σ Φ := by
  intro L hl n η heta
  obtain ⟨δ,pδ,r⟩ := det L hl n η heta
  refine ⟨δ,pδ,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu s hs x
  obtain ⟨D,hx,hy⟩ := c
  let t := baseTime s h
  let τ := fun _ : S => t
  let ht : IsStoppingTime G (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const G t
  let V := Shift.randomPRM D ht
  let k := SHEClosed.Joint.scaling a.val γ
  have ax := (Shift.jump_of_solution hx).restart ht
  have ay := (Shift.jump_of_solution hy).restart ht
  obtain ⟨K,hK,hc,_,good⟩ := paired_jump_restart t hx hy
  letI : IsMarkovKernel K := hK
  have hz : Measurable (pack (cutPath s h X) (cutPath s h Y) (cutField s h u)
      (cutField s h v) (allMarks V)) :=
    (meas_full ax.paths (jump_local ax) (meas_allMarks V)).prodMk
      (meas_full ay.paths (jump_local ay) (meas_allMarks V))
  have tests := readings hx.paths hy.paths (stableMassVariation hx.weakSolution).1
    (stableMassVariation hy.weakSolution).1 mΦ dom hh hs γ k σ x n hz hc
    (G:=Shift.filtration ht) ax.paths.predictable (jump_local ax)
    ay.paths.predictable (jump_local ay)
  filter_upwards [good,tests] with ω hω htest
  intro inside loss
  obtain ⟨U,X',Y',_,_,p,q,e,_⟩ := hω
  let R := fibre₂ V (cutField s h u) (cutField s h v) (Mark.see (G t)) (Mark.see (G t) ω)
  have h₁ : inBox L (zoomState (X t ω) h k x) := inside.1
  have h₂ : inBox L (zoomState (Y t ω) h k x) := inside.2
  have fx := Shift.jump_start_iff.mpr ⟨nonzero_in_box hl h₁,p⟩
  have fy := Shift.jump_start_iff.mpr ⟨nonzero_in_box hl h₂,q⟩
  obtain ⟨i,eq,beq⟩ := read_on_fibre (M:=extended₂ R) (G:=joined₂ R (Shift.filtration ht))
    (X':=X') (Y':=Y') (u':=leftM R) (v':=rightM R) (g:=allMarks U) mΦ hh htest
    p.1.paths.predictable (jump_local p.1) q.1.paths.predictable (jump_local q.1)
    ((meas_full p.1.paths (jump_local p.1) (meas_allMarks U)).prodMk
      (meas_full q.1.paths (jump_local q.1) (meas_allMarks U))) e
  exact beq.trans_le (r (Q:=extended₂ R) (G:=joined₂ R (Shift.filtration ht)) (μ:=X t ω) (ν:=Y t ω)
    (X:=X') (Y:=Y') (u:=leftM R) (v:=rightM R) ⟨U,fx,fy⟩ h hh hu x h₁ h₂ i (eq.symm.trans_le loss))

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.nonzero_in_box
#print axioms SHEUnified.Group11.Fibre.DF5.nonzero_in_box
#check @SHEUnified.Group11.Fibre.DF5.Deterministic
#print axioms SHEUnified.Group11.Fibre.DF5.Deterministic
#check @SHEUnified.Group11.Fibre.DF5.white_rigid
#print axioms SHEUnified.Group11.Fibre.DF5.white_rigid
#check @SHEUnified.Group11.Fibre.DF5.jump_rigid
#print axioms SHEUnified.Group11.Fibre.DF5.jump_rigid
