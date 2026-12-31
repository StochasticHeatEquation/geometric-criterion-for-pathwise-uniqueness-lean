import Unified.Local17.ScaledComparison
/- Source replay 24c8b2aa ScaledDrivers, with Local17's focus and exponent. -/

/- Parabolic covariance of the one-state kernels for the full parameter
range. The comparison concerns laws across arbitrary pairs of spaces,
without identifying solutions on a common driver. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

open Unified.Stable Absorb
open Physical (whiteExistence jumpExistence)

noncomputable def zoomLaw (ν : Measure ℝ) (h k x : ℝ) :=
  ENNReal.ofReal (h ^ (-k-1/2)) • ν.map (fun z => (z-x)/Real.sqrt h)

universe v w
variable {s x γ : ℝ} {μ : State} {a : Index}

theorem focusZero (s k x : ℝ) : focus s k x 0 = 0 := by
  apply Subtype.ext
  change zoomLaw (0 : Measure ℝ) s k x = 0
  simp [zoomLaw]

theorem focusNonzero (hs : 0 < s) (k x : ℝ) (hμ : μ ≠ 0) : focus s k x μ ≠ 0 := by
  intro e
  have h := congrArg (fun ν : State => (ν : Measure ℝ) univ) e
  change zoomLaw μ s k x univ = (0:ℝ≥0∞) at h
  rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop)
    MeasurableSet.univ,preimage_univ] at h
  have m := (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  exact hμ (Subtype.ext (Measure.ext fun A _ => measure_mono_null (subset_univ A) m))

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {N : MarkedPRM a P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Δ : Type w} [m' : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 m'} [G.IsRightContinuous] [G.IsComplete Q]
    {V : WhiteNoise Q G} {D : MarkedPRM a Q G}
    {Y : Paths.Process Δ} {v : Paths.Field Δ}

theorem whiteScaling (hs : 0 < s) (h : Gaussian.Solution W γ μ X u)
    (d : Gaussian.Solution V γ (focus s (Physical.powerIndex 2 γ) x μ) Y v) (t : ℝ≥0) :
    (P.map (X (s*(t:ℝ)).toNNReal)).map (focus s (Physical.powerIndex 2 γ) x) = Q.map (Y t) :=
  scaledMarginal hs (scalingBalance (by norm_num : (0:ℝ)<2) h.admissible.2)
    (white_evolution (Shift.white_start_iff.mp h).2)
    (white_evolution (Shift.white_start_iff.mp d).2) t

theorem jumpScaling (hs : 0 < s) (h : LocalSolution N γ μ X u)
    (d : LocalSolution D γ (focus s (Physical.powerIndex a.val γ) x μ) Y v) (t : ℝ≥0) :
    (P.map (X (s*(t:ℝ)).toNNReal)).map (focus s (Physical.powerIndex a.val γ) x) = Q.map (Y t) :=
  scaledMarginal hs (scalingBalance (zero_lt_one.trans a.property.1) h.admissible.2)
    (jump_evolution (Shift.jump_start_iff.mp h).2)
    (jump_evolution (Shift.jump_start_iff.mp d).2) t

theorem whiteZoomKernel (W : WhiteNoise P F) (g : 1/2 ≤ γ ∧ γ < 1) (ex : whiteExistence.{v} γ) :
    Physical.scaling (Shift.whiteKernel.{v} g) (Physical.powerIndex 2 γ) := by
  intro s t x hs ht _ ν
  by_cases ne : ν = 0
  · rw [ne,focusZero,whiteStateZero W,whiteStateZero W,Measure.map_dirac' (Physical.focus_meas _ _ _),focusZero]
  obtain ⟨S,mS,H,pH,A,rA,cA,U,Z,f,h⟩ := ex ν ne
  obtain ⟨S',mS',H',pH',A',rA',cA',U',Z',f',d⟩ := ex _ (focusNonzero hs (Physical.powerIndex 2 γ) x ne)
  have b := whiteScaling hs h d (t/s).toNNReal
  rw [Real.coe_toNNReal _ (div_nonneg ht hs.le),mul_div_cancel₀ _ hs.ne',
    Shift.white_from_state (Shift.white_start_iff.mp h).2,
    Shift.white_from_state (Shift.white_start_iff.mp d).2] at b
  exact b

theorem jumpZoomKernel (N : MarkedPRM a P F) (g : 1/a.val ≤ γ ∧ γ < 1)
    (ex : jumpExistence.{v} a γ) :
    Physical.scaling (Shift.jumpKernel.{v} (b:=a) g) (Physical.powerIndex a.val γ) := by
  intro s t x hs ht _ ν
  by_cases ne : ν = 0
  · rw [ne,focusZero,jumpStateZero N,jumpStateZero N,Measure.map_dirac' (Physical.focus_meas _ _ _),focusZero]
  obtain ⟨S,mS,H,pH,A,rA,cA,U,Z,f,h⟩ := ex ν ne
  obtain ⟨S',mS',H',pH',A',rA',cA',U',Z',f',d⟩ := ex _ (focusNonzero hs (Physical.powerIndex a.val γ) x ne)
  have b := jumpScaling hs h d (t/s).toNNReal
  rw [Real.coe_toNNReal _ (div_nonneg ht hs.le),mul_div_cancel₀ _ hs.ne',
    Shift.jump_from_state (Shift.jump_start_iff.mp h).2,
    Shift.jump_from_state (Shift.jump_start_iff.mp d).2] at b
  exact b

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.zoomLaw
#print axioms Unified.Local17.Rescale.zoomLaw
#check Unified.Local17.Rescale.focusZero
#print axioms Unified.Local17.Rescale.focusZero
#check Unified.Local17.Rescale.focusNonzero
#print axioms Unified.Local17.Rescale.focusNonzero
#check Unified.Local17.Rescale.whiteScaling
#print axioms Unified.Local17.Rescale.whiteScaling
#check Unified.Local17.Rescale.jumpScaling
#print axioms Unified.Local17.Rescale.jumpScaling
#check Unified.Local17.Rescale.whiteZoomKernel
#print axioms Unified.Local17.Rescale.whiteZoomKernel
#check Unified.Local17.Rescale.jumpZoomKernel
#print axioms Unified.Local17.Rescale.jumpZoomKernel
