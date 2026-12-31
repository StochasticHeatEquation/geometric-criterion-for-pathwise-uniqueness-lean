import DF5R6Chart

/-! Local sign needs the eigenfunction but no quantitative zoom bound.
We use the backward-heat bound at each of the two scales directly. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
open Unified.Local17 Unified.JointTransport SHEUnified.Group11.Fibre.DF5
set_option maxRecDepth 1600
set_option maxHeartbeats 950000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


variable {K : Physical.Law} {ν : FiniteMeasure ℝ} {b : ℝ}

theorem restart_eigen (px : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ t, Shift.Transition P F X t (K t)) (z : zoomKernel K k)
    (e : Rigidity.Spectral K k ρ Φ) : restartInput P F Φ X k ρ := by
  intro d T x hd ht
  have big : 0 < 402*d := by positivity
  have le : d ≤ 402*d := by linarith
  have i := dominatedObservation px.adapted px.initial mean e.meas e.weight hd k T x
  have cp := zoomConditional px.adapted tr z e.meas hd le ht x i
  exact cp.mono fun ω hw =>
    hw.trans (e.eigen _ ⟨div_pos hd big,(div_le_one big).mpr le⟩ _)

theorem sign_eigen (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : backwardHeat P F X) (my : backwardHeat P F Y)
    (tx : ∀ t, Shift.Transition P F X t (K t)) (ty : ∀ t, Shift.Transition P F Y t (K t))
    (z : zoomKernel K k) (e : Rigidity.Spectral K k ρ Φ)
    (hh : 0 < h) (hs : 400*h < s) (x : ℝ) :
    0 ≤ᵐ[P] zoomLoss P F Φ X Y k ρ h (s+2*h) x := by
  let t := s+2*h
  have le : 402*h ≤ t := by unfold t; linarith
  have h₀ : 0 < 402*h := by positivity
  have dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ := e.weight
  have ix {r : ℝ} (hr : 0 < r) := dominatedObservation px.adapted px.initial mx e.meas dom hr
  have iy {r : ℝ} (hr : 0 < r) := dominatedObservation py.adapted py.initial my e.meas dom hr
  exact (zoomDefect (ix hh k t x) (iy hh k t x) (ix h₀ k t x) (iy h₀ k t x)
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (t-402*h).toNNReal hh (restart_eigen px mx tx z e _ _ x hh le)
      (restart_eigen py my ty z e _ _ x hh le)).2.1

theorem white_eigen_sign (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ) :
    EveryWindow.{w} .white γ b ρ Φ (fun r => 0 ≤ r.loss) := by
  rw [← Theory15.white_universe.{w,z} hg] at e
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨W,hx,hy⟩ := c
  have z := whiteZoomKernel W hg (Physical.white_exists_all.{w} hg)
  exact sign_eigen hx.paths hy.paths (gaussianBackwardHeat hx.weakSolution)
    (gaussianBackwardHeat hy.weakSolution) (Shift.white_transition hx)
    (Shift.white_transition hy) z e hh hl x

theorem jump_eigen_sign (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ) :
    EveryWindow.{w} (.jump a) γ b ρ Φ (fun r => 0 ≤ r.loss) := by
  rw [← Theory15.jump_universe.{w,z} (b:=a) hg] at e
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨D,hx,hy⟩ := c
  have z := jumpZoomKernel D hg (Physical.jump_exists_all.{w} (a:=a) hg)
  exact sign_eigen hx.paths hy.paths (stableBackwardHeat hx.weakSolution)
    (stableBackwardHeat hy.weakSolution) (Shift.jump_transition hx)
    (Shift.jump_transition hy) z e hh hl x

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.restart_eigen
#print axioms CriticalGeometry.DF5.restart_eigen
#check @CriticalGeometry.DF5.sign_eigen
#print axioms CriticalGeometry.DF5.sign_eigen
#check @CriticalGeometry.DF5.white_eigen_sign
#print axioms CriticalGeometry.DF5.white_eigen_sign
#check @CriticalGeometry.DF5.jump_eigen_sign
#print axioms CriticalGeometry.DF5.jump_eigen_sign
