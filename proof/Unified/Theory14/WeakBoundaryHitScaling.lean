import Unified.Theory14.WeakBoundaryHitInput

/-! Exact physical hit probability at deterministic time T. The
preterminal marginal includes time zero when r = √T. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
namespace Unified.Theory14

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {K : Local17.Physical.Law} {α γ k T ρ A D : ℝ}

def canonicalBoundary (X : Paths.Process Ω) (T : ℝ) (w : Ω) : Set ℝ :=
  frontier {y | (Shift.recoveredProfile (X T.toNNReal w) y : ℝ) = 0}

/-- Record the original equation and identify the kernel in the universe
of the solution. The kernel equalities are reflexive in each application. -/
def BoundarySolution (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsRightContinuous] [F.IsComplete P] (K : Local17.Physical.Law) (α γ : ℝ)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  (∃ (W : WhiteNoise P F) (s : Gaussian.WeakSolution W γ μ X u),
    α = 2 ∧ K = Shift.whiteKernel.{v} s.admissible) ∨
  (∃ (d : Stable.Index) (N : Stable.MarkedPRM d P F) (s : Stable.LocalWeakSolution N γ μ X u),
    α = d.val ∧ K = Shift.jumpKernel.{v} (b := d) s.admissible)

theorem BoundarySolution.data (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) :
    Local17.Physical.realizedHeat K α μ P F X u ∧
    zoomKernel K (Local17.Physical.powerIndex α γ) ∧
    ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)) := by
  rcases sol with ⟨W,s,rfl,rfl⟩ | ⟨d,N,s,rfl,rfl⟩
  · refine ⟨Local17.Physical.white_weak_heat hm s,
      Local17.Physical.actual_scaling (Local17.Physical.white_actual_law.{v} s.admissible),?_⟩
    filter_upwards [s.paths.gaussian rfl] with w hw
    exact (hw.tendsto _).mono_left nhdsWithin_le_nhds
  · exact ⟨Local17.Physical.jump_weak_heat hm s,
      Local17.Physical.actual_scaling (Local17.Physical.jump_actual_law.{v} (a := d) s.admissible),
      SHEClosed.Actual.stable_left s (Real.toNNReal_pos.mpr ht)⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem boundary_zoom_read (hX : Local17.Physical.realizedHeat K α μ P F X u)
    (z : zoomKernel K k) {Φ : FiniteMeasure ℝ → ℝ} (mf : Measurable Φ)
    {h : ℝ} (hh : 0 < h) (le : h ≤ T) (x : ℝ) :
    (∫ w, atZoom Φ X k h T x w ∂P) = unitQ K k (h/T) Φ (focus T k x μ) := by
  rw [← scaledRead z mf hh le,← hX.2.1 (T-h).toNNReal]
  exact (integral_map (hX.1.adapted.measurable (i := (T-h).toNNReal)).aemeasurable
    (mf.comp (focusMeas h k x)).aestronglyMeasurable).symm

theorem weak_boundary_conditional (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) :
    hitLaw P F (unitHit K) X (Local17.Physical.powerIndex α γ) ht (canonicalBoundary X T) := by
  obtain ⟨hX,z,hl⟩ := sol.data hm ht
  obtain ⟨f,_,hf⟩ := hX.1.fixed T.toNNReal (Real.toNNReal_pos.mpr ht)
  refine hitFromState (v := fun w => ⇑(Shift.recoveredProfile (X T.toNNReal w)))
    hX.1.adapted ht hl hX.2.2.1 z (fun _ => ContinuousMap.continuous _) ?_
  filter_upwards [hf] with w hw
  exact Shift.recover_spec ⟨f w,hw⟩

theorem weak_boundary_hit_scaling (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (x r : ℝ) (hr : 0 < r) (le : r ≤ Real.sqrt T) :
    P.real (ballHit (canonicalBoundary X T) x r) =
      unitQ K (Local17.Physical.powerIndex α γ) (r^2/T) (unitHit K)
        (focus T (Local17.Physical.powerIndex α γ) x μ) := by
  obtain ⟨hX,z,_⟩ := sol.data hm ht
  have law := weak_boundary_conditional sol hm ht
  have i := hitIntegrable (G := dyadicInfo F ht) (law.1 x r hr)
  have h : r^2 ≤ T := (pow_le_pow_left₀ hr.le le 2).trans_eq (Real.sq_sqrt ht.le)
  have e := law.2 (r^2) x (sq_pos_of_pos hr) h
  rw [Real.sqrt_sq hr.le] at e
  rw [← hitIntegral i,← integral_condExp (F.le (T-r^2).toNNReal)]
  exact (integral_congr_ae e).trans (boundary_zoom_read hX z (unitHitMeas K) (sq_pos_of_pos hr) h x)

end Unified.Theory14
