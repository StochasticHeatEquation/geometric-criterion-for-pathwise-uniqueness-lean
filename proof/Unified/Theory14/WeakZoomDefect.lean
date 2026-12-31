import Unified.Theory14.WeakZoomRestart

/-! Decay of the integrated defect for the two marginals of one driver. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
namespace Unified.Theory14
open SHEClosed.Joint (scaling)

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X Y : Paths.Process Ω} {u z : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {K : Local17.Physical.Law} {α γ ρ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

def SharedZoomDriver (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (K : Local17.Physical.Law) (α γ : ℝ)
    (μ : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u z : Paths.Field Ω) : Prop :=
  (∃ (W : WhiteNoise P F) (s : Gaussian.WeakSolution W γ μ X u),
    Gaussian.WeakSolution W γ μ Y z ∧ α = 2 ∧ K = Shift.whiteKernel.{v} s.admissible) ∨
  (∃ (d : Stable.Index) (N : Stable.MarkedPRM d P F) (s : Stable.LocalWeakSolution N γ μ X u),
    Stable.LocalWeakSolution N γ μ Y z ∧ α = d.val ∧ K = Shift.jumpKernel.{v} (b := d) s.admissible)

theorem SharedZoomDriver.marginals (pair : SharedZoomDriver P F K α γ μ X Y u z) :
    BoundarySolution P F K α γ μ X u ∧ BoundarySolution P F K α γ μ Y z := by
  rcases pair with ⟨W,s,t,rfl,rfl⟩ | ⟨d,N,s,t,rfl,rfl⟩
  · exact ⟨.inl ⟨W,s,rfl,rfl⟩,.inl ⟨W,t,rfl,rfl⟩⟩
  · exact ⟨.inr ⟨d,N,s,rfl,rfl⟩,.inr ⟨d,N,t,rfl,rfl⟩⟩

/-- Only the D = 128 member of the window estimates. -/
def ZoomWindows (P : Measure Ω) (X : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ C : ℝ, weightInput P X k ρ 128 a b C

/-- The same conditioning time as in the physical local error. -/
theorem stepLoss_clock {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ : ℝ) (n : ℕ) (s x : ℝ) :
    let h := scale n
    let l := s + 2*h
    stepLoss P F Φ X Y k ρ n s x =
      ∫ ω, defect P F (s-400*h).toNNReal ρ
        (atZoom Φ X k h l x) (atZoom Φ Y k h l x)
        (atZoom Φ X k (402*h) l x) (atZoom Φ Y k (402*h) l x) ω ∂P := by
  dsimp only [stepLoss,expectedLoss,zoomLoss]
  rw [show s+2*scale n-402*scale n = s-400*scale n by ring]

def ZoomDefectDecay (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    let L := stepLoss P F Φ X Y k ρ
    (∀ᶠ n in atTop, 400*scale n < a ∧
      (∀ s ∈ Icc a b, Integrable (fun x => weight x * L n s x)) ∧
      IntegrableOn (fun s => ∫ x, weight x * L n s x) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, ∫ x, weight x * L n s x) / scale n^ρ) atTop (𝓝 0)

theorem weak_zoom_defect_decay (pair : SharedZoomDriver P F K α γ μ X Y u z)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) r Φ ν = r^ρ * Φ ν)
    (wx : ZoomWindows P X (scaling α γ) ρ) (wy : ZoomWindows P Y (scaling α γ) ρ) :
    ZoomDefectDecay P F Φ X Y (scaling α γ) ρ := by
  obtain ⟨sx,sy⟩ := pair.marginals
  have rx := weak_zoom_restart sx hm hp hu mf dom eig
  have ry := weak_zoom_restart sy hm hp hu mf dom eig
  intro a b ha ab
  have px := (sx.data hm ha).1.1
  have py := (sy.data hm ha).1.1
  obtain ⟨_,ix⟩ := wx a (b+2) ha (by linarith)
  obtain ⟨_,iy⟩ := wy a (b+2) ha (by linarith)
  obtain ⟨N,ib,pos,mono,tel⟩ := areaSequence px py mf dom rx ry ha ix iy
  let L := stepLoss P F Φ X Y (scaling α γ) ρ
  let J := fun n s => ∫ x, weight x * L n s x
  have it := lossTransportIntegrable (ρ := ρ) (L := J) ab ib tel
  obtain ⟨M,anti,nn,bound⟩ := defectTransport (ρ := ρ) (D := J) ab.le ib pos mono tel
  refine ⟨?_,defectDecay anti nn bound⟩
  filter_upwards [it,scalesSmall ha] with n hn small
  have ph := scalePos n
  refine ⟨by linarith,?_,hn⟩
  intro s hs
  have hl := shiftedTime n hs
  exact (zoomDrop px py mf dom rx ry ix iy hl ph (small.le.trans hl.1)).1

end Unified.Theory14
