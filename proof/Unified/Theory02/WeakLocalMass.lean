import Unified.Theory02.WhiteStage
import Unified.Theory01.JumpStage
import Unified.Theory15.WeakBoundaryBoxes
import Unified.Theory15.Vague
import Unified.Theory15.Support
import Actual.FullSolution
import DriverSquare
import TraceEvents
import ScaledDrivers
import UnitWeights
import SpliceLaw
import ZeroState
import QuarterHeat
import BoxTests

open MeasureTheory ProbabilityTheory Filter Set Unified SheTheorem Unified.Stable
open SHEClosed.Actual SHEClosed.Joint CriticalGeometry
open scoped NNReal ENNReal

namespace Unified.Theory02
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- The same test vanishes at both endpoints, even when the limiting
measure has atoms there. No change to the past event or the moments. -/
theorem local_moments_open {G H : Filtration ℕ m} {j : ℕ} {E : Set Ω}
    {a b C : ℝ} {Y : ℕ → Ω → ℝ → ℝ}
    (test : localMoments P G j E (Icc a b) C Y H) :
    localMoments P G j E (Ioo a b) C Y H := by
  obtain ⟨me,g,n,off,past,mom⟩ := test
  refine ⟨me,g,n,?_,past,mom⟩
  have closed : IsClosed {y | g y = 0} := isClosed_eq g.continuous continuous_const
  have left : Iio a ⊆ {y | g y = 0} :=
    fun y hy => off y fun h => (not_lt_of_ge h.1) hy
  have right : Ioi b ⊆ {y | g y = 0} :=
    fun y hy => off y fun h => (not_lt_of_ge h.2) hy
  intro y hy
  by_cases h : a < y
  · have le : b ≤ y := le_of_not_gt (fun lt => hy ⟨h,lt⟩)
    exact closure_minimal right closed (by rw [closure_Ioi]; exact le)
  · exact closure_minimal left closed (by rw [closure_Iio]; exact le_of_not_gt h)

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {B : Ω → Measure ℝ}
    {K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)}
    {α γ A D θ ρ T β L : ℝ}

/-- The second moment is tested on each past event separately, via
unitTwoFromCovariance. No unconditional two-centre bound is used. -/
theorem local_mass_from_heat {k q H : ℝ}
    (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ t, Shift.Transition P F X t (K t)) (scale : zoomKernel K k)
    (hH : 0 ≤ H) (hq : 1 < q) (power : backwardPower P F X k q H)
    (joint : spliceInput P F Φ X k T)
    (ht : 0 < T) (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K k ρ A)
    (eigen : ∀ ν, unitQ K k (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X k ρ ht B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂P, w ∈ markedBox X k T β L x j →
      c ≤ P[{w | 0 < B w (Ioo (x-Real.sqrt (T*β^j)) (x+Real.sqrt (T*β^j)))}.indicator
        (fun _ => (1:ℝ)) | F (T-T*β^j).toNNReal] w := by
  have steps := fromFiveWeights path.adapted path.initial mean tr scale hw T
  have half := halfFromEigen path.adapted path.initial mean tr scale mf dom eigen T
  have cov := covarianceFromSplice mean mf dom hθ reg joint
  have laws := stepsToPowers path steps
  have profiles := (fourToProfiles (powersToFour ht laws)).1
  have mom := dyadicMomentsOfProfile path mf dom ht profiles
  obtain ⟨a,U,ha,hU,cut⟩ := quarterFromHeat mean power hH hq ht hl hb sb
  obtain ⟨d,M,hd,hM,est⟩ :=
    estimatesFromQuarter path mf dom low ht hb sb ratio hr steps ha hU hq cut
  obtain ⟨C,hC,two⟩ := unitTwoFromCovariance path mf dom hr (by linarith) profiles half cov hM
  obtain ⟨_,_,uni⟩ := powerUniform ht (by norm_num) (by norm_num) laws.1
  obtain ⟨g,cg⟩ := testCutExists
  have pos : 0 < 1 + (d⁻¹)^2 * (kernelCost C ρ).toReal := by positivity
  refine ⟨_,inv_pos.mpr pos,fun j x => ?_⟩
  have test := boxToTest (ht := ht) (hb := hb) (hb' := sb)
    path mf dom hr hr' uni hd est hC two cg j x (Subset.refl _)
  exact positiveByTest path mf dom ht mom half lim measurableSet_Ioo pos (local_moments_open test)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem mass_ratio_range (ratio : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d) :
    0 < β ∧ β < 1 ∧ ∃ d : ℕ, β = (1/2:ℝ)^d := by
  obtain ⟨d,hd,rfl⟩ := ratio
  refine ⟨by positivity,?_,d,rfl⟩
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hd) (by norm_num)

theorem weak_local_mass_detection_white {W : WhiteNoise P F}
    (weak : Gaussian.WeakSolution W γ μ X u)
    (hμ : μ ≠ 0) (ht : 0 < T) (hl : 0 < L)
    (ratio : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights (Shift.whiteKernel.{v} weak.admissible) (scaling 2 γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.whiteKernel.{v} weak.admissible) (scaling 2 γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X (scaling 2 γ) ρ ht B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂P,
      w ∈ markedBox X (scaling 2 γ) T β L x j →
      c ≤ P[{w | 0 < B w (Ioo (x-Real.sqrt (T*β^j)) (x+Real.sqrt (T*β^j)))}.indicator
        (fun _ => (1:ℝ)) | F (T-T*β^j).toNNReal] w := by
  have sol := (Regularity.gaussian_iff hμ).mpr weak
  have ex := WhiteTerminal.existence.{v} weak.admissible
  have joint : spliceInput P F Φ X (scaling 2 γ) T :=
    whiteSpliceOfStages sol mf dom ex fun _ hh _ =>
      WhiteTerminal.half_approximation.{v,0} Tight.auxiliaryIndex weak.admissible hh
  obtain ⟨hb,sb,dy⟩ := mass_ratio_range ratio
  have pb : 0 ≤ whiteBound γ 2 := ENNReal.toReal_nonneg
  exact local_mass_from_heat sol.paths (gaussianBackwardHeat weak) (Shift.white_transition sol)
    (whiteZoomKernel W weak.admissible ex) (by unfold powerFactor; positivity) (by norm_num)
    (resolvedWhitePower sol (show (1:ℝ) ≤ 2 by norm_num) ex) joint
    ht hl hb sb dy hr hr' mf dom low hθ reg hw eigen lim

theorem weak_local_mass_detection_jump {δ : Index} {N : MarkedPRM δ P F}
    (weak : LocalWeakSolution N γ μ X u)
    (hμ : μ ≠ 0) (ht : 0 < T) (hl : 0 < L)
    (ratio : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights (Shift.jumpKernel.{v} (b:=δ) weak.admissible) (scaling δ.val γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.jumpKernel.{v} (b:=δ) weak.admissible) (scaling δ.val γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X (scaling δ.val γ) ρ ht B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂P,
      w ∈ markedBox X (scaling δ.val γ) T β L x j →
      c ≤ P[{w | 0 < B w (Ioo (x-Real.sqrt (T*β^j)) (x+Real.sqrt (T*β^j)))}.indicator
        (fun _ => (1:ℝ)) | F (T-T*β^j).toNNReal] w := by
  have sol := (Regularity.stable_iff hμ).mpr weak
  have ex := Theory01.JumpTerminal.existence.{v} (δ:=δ) weak.admissible
  let q := (δ.val+1)/2
  have hq : 1 < q := by unfold q; linarith [δ.property.1]
  have lt : q < δ.val := by unfold q; linarith [δ.property.1]
  have pb : 0 ≤ jumpBound δ γ q := ENNReal.toReal_nonneg
  obtain ⟨hb,sb,dy⟩ := mass_ratio_range ratio
  exact local_mass_from_heat sol.paths (stableBackwardHeat weak) (Shift.jump_transition sol)
    (jumpZoomKernel N weak.admissible ex) (by unfold powerFactor; positivity) hq
    (resolvedJumpPower sol hq.le lt ex) (Theory01.JumpTerminal.splice (t:=T) sol mf dom)
    ht hl hb sb dy hr hr' mf dom low hθ reg hw eigen lim

/-- Take d = 1 for all dyadic scales, including the initial j = 0.
The exceptional null set may depend on the fixed centre and scale. -/
theorem weak_local_mass_detection
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (hμ : μ ≠ 0) (ht : 0 < T) (hl : 0 < L)
    (ratio : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (eigen : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X (scaling α γ) ρ ht B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂P,
      w ∈ markedBox X (scaling α γ) T β L x j →
      c ≤ P[{w | 0 < B w (Ioo (x-Real.sqrt (T*β^j)) (x+Real.sqrt (T*β^j)))}.indicator
        (fun _ => (1:ℝ)) | F (T-T*β^j).toNNReal] w := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
  · exact weak_local_mass_detection_white h hμ ht hl ratio hr hr' mf dom low hθ reg hw eigen lim
  · exact weak_local_mass_detection_jump h hμ ht hl ratio hr hr' mf dom low hθ reg hw eigen lim

theorem weak_marked_mass_detection
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (hμ : μ ≠ 0) (ht : 0 < T) (hl : 0 < L)
    (ratio : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (eigen : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X (scaling α γ) ρ ht B)
    (hb : 0 < β) (sb : β < 1) :
    Theory15.Detection P (Theory15.cuts F ht hb sb) (markedBox X (scaling α γ) T β L)
      T β (fun O => {w | 0 < B w O}) := by
  obtain ⟨c,hc,lower⟩ :=
    weak_local_mass_detection sol hμ ht hl ratio hr hr' mf dom low hθ reg hw eigen lim
  refine ⟨?_,⟨c,hc,?_⟩,?_⟩
  · intro l r _
    have pre : (⨆ n, dyadicInfo F ht n) ≤ ⨆ j, Theory15.cuts F ht hb sb j :=
      iSup_le fun n => Theory15.past_le F ht hb sb (halfScaleRange ht n).1
    have ms := measurableSet_lt (measurable_const (a := (0:ℝ≥0∞)))
      ((Measure.measurable_coe (measurableSet_Ioo (a:=l) (b:=r))).comp (lim.1.mono pre le_rfl))
    exact (stronglyMeasurable_const.indicator ms).aestronglyMeasurable
  · intro j x
    rw [Theory15.interval,Theory15.radius_eq ht hb]
    exact lower j x
  · intro U V sub w hw'
    exact lt_of_lt_of_le hw' (measure_mono sub)

/-- Only this application uses the additional unit hit and drift bounds,
at exactly the same ratio and box as the mass test. -/
theorem weak_local_mass_on_hit {l a z r C A₀ : ℝ}
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (hμ : μ ≠ 0) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (low : positiveBoxes Φ)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (eigen : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (lim : boundaryLimit P F Φ X (scaling α γ) ρ ht B)
    (est : Theory15.BoundaryEstimates K (scaling α γ) ρ A₀ C β L)
    (la : l < a) (az : a ≤ z) (zr : z < r) :
    ∀ᵐ w ∂P, (Theory15.recoveredBoundary X T w ∩ Icc a z).Nonempty →
      0 < B w (Ioo l r) := by
  have detect := weak_marked_mass_detection sol hμ ht est.box est.dyadic hr hr' mf dom
    low hθ reg hw eigen lim est.ratio.1 est.ratio.2
  obtain ⟨centres,count,_,visits⟩ :=
    Theory15.weak_boundary_box_recurrence sol ht est la az zr
  have read := detect.read ht est.ratio.1 count (la.trans (az.trans_lt zr))
  filter_upwards [read,visits] with w hw ret hit
  apply hw
  apply (ret hit).mono
  rintro j ⟨x,hx,sub,mark⟩
  refine ⟨x,hx,mark,?_⟩
  rw [Theory15.interval,Theory15.radius_eq ht est.ratio.1]
  exact sub

end Unified.Theory02

#check @SHEClosed.Actual.Regularity.gaussian_iff
#print axioms SHEClosed.Actual.Regularity.gaussian_iff
#check @SHEClosed.Actual.Regularity.stable_iff
#print axioms SHEClosed.Actual.Regularity.stable_iff
#check @Unified.Theory02.WhiteTerminal.existence
#print axioms Unified.Theory02.WhiteTerminal.existence
#check @Unified.Theory02.WhiteTerminal.half_approximation
#print axioms Unified.Theory02.WhiteTerminal.half_approximation
#check @Unified.Theory01.JumpTerminal.existence
#print axioms Unified.Theory01.JumpTerminal.existence
#check @Unified.Theory01.JumpTerminal.splice
#print axioms Unified.Theory01.JumpTerminal.splice
#check @Unified.Shift.white_transition
#print axioms Unified.Shift.white_transition
#check @Unified.Shift.jump_transition
#print axioms Unified.Shift.jump_transition
#check @CriticalGeometry.whiteSpliceOfStages
#print axioms CriticalGeometry.whiteSpliceOfStages
#check @CriticalGeometry.gaussianBackwardHeat
#print axioms CriticalGeometry.gaussianBackwardHeat
#check @CriticalGeometry.stableBackwardHeat
#print axioms CriticalGeometry.stableBackwardHeat
#check @CriticalGeometry.whiteZoomKernel
#print axioms CriticalGeometry.whiteZoomKernel
#check @CriticalGeometry.jumpZoomKernel
#print axioms CriticalGeometry.jumpZoomKernel
#check @CriticalGeometry.covarianceFromSplice
#print axioms CriticalGeometry.covarianceFromSplice
#check @CriticalGeometry.fromFiveWeights
#print axioms CriticalGeometry.fromFiveWeights
#check @CriticalGeometry.stepsToPowers
#print axioms CriticalGeometry.stepsToPowers
#check @CriticalGeometry.powersToFour
#print axioms CriticalGeometry.powersToFour
#check @CriticalGeometry.fourToProfiles
#print axioms CriticalGeometry.fourToProfiles
#check @CriticalGeometry.halfFromEigen
#print axioms CriticalGeometry.halfFromEigen
#check @CriticalGeometry.resolvedWhitePower
#print axioms CriticalGeometry.resolvedWhitePower
#check @CriticalGeometry.resolvedJumpPower
#print axioms CriticalGeometry.resolvedJumpPower
#check @CriticalGeometry.quarterFromHeat
#print axioms CriticalGeometry.quarterFromHeat
#check @CriticalGeometry.estimatesFromQuarter
#print axioms CriticalGeometry.estimatesFromQuarter
#check @CriticalGeometry.unitTwoFromCovariance
#print axioms CriticalGeometry.unitTwoFromCovariance
#check @CriticalGeometry.boxToTest
#print axioms CriticalGeometry.boxToTest
#check @CriticalGeometry.dyadicMomentsOfProfile
#print axioms CriticalGeometry.dyadicMomentsOfProfile
#check @CriticalGeometry.positiveByTest
#print axioms CriticalGeometry.positiveByTest
#check @CriticalGeometry.testCutExists
#print axioms CriticalGeometry.testCutExists
#check @CriticalGeometry.powerUniform
#print axioms CriticalGeometry.powerUniform
#check @CriticalGeometry.markedBox
#print axioms CriticalGeometry.markedBox
#check @CriticalGeometry.hitBox
#print axioms CriticalGeometry.hitBox
#check @CriticalGeometry.boundaryLimit
#print axioms CriticalGeometry.boundaryLimit
#check @Unified.Theory15.past_le
#print axioms Unified.Theory15.past_le
#check @Unified.Theory15.Detection.read
#print axioms Unified.Theory15.Detection.read
#check @Unified.Theory15.weak_boundary_box_recurrence
#print axioms Unified.Theory15.weak_boundary_box_recurrence
#check @Unified.Theory15.BoundaryPower
#print axioms Unified.Theory15.BoundaryPower
#check @Unified.Theory15.BoundaryEstimates
#print axioms Unified.Theory15.BoundaryEstimates
#check @Unified.Theory02.local_moments_open
#print axioms Unified.Theory02.local_moments_open
#check @Unified.Theory02.local_mass_from_heat
#print axioms Unified.Theory02.local_mass_from_heat
#check @Unified.Theory02.mass_ratio_range
#print axioms Unified.Theory02.mass_ratio_range
#check @Unified.Theory02.weak_local_mass_detection_white
#print axioms Unified.Theory02.weak_local_mass_detection_white
#check @Unified.Theory02.weak_local_mass_detection_jump
#print axioms Unified.Theory02.weak_local_mass_detection_jump
#check @Unified.Theory02.weak_local_mass_detection
#print axioms Unified.Theory02.weak_local_mass_detection
#check @Unified.Theory02.weak_marked_mass_detection
#print axioms Unified.Theory02.weak_marked_mass_detection
#check @Unified.Theory02.weak_local_mass_on_hit
#print axioms Unified.Theory02.weak_local_mass_on_hit
