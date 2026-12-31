import STV8Gate
import Unified.Theory07.Wiener

/-! The Wiener integral in Signed43.MassLaw, read in elapsed time.
The same initial restriction may be imposed in physical space or by
the first stage itself. No further assertion about a backward test is
needed if the physical conditional mass identity is already available. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}
    {δ : Ω → State} {ζ : ℝ≥0 → Ω → State}

def elapsedDomain (p' : Trial P F q H a K C (s J)) : Set (ℝ≥0 × ℝ) :=
  {pt | pt.2 ∈ p'.J (pt.1 + p'.t)}

theorem wiener_test (p' : Trial P F q H a K C (s J)) (y : ℝ) :
    Wiener.real {w : PathR | ∀ r ≤ 2-p'.t, (r,y+w r) ∈ elapsedDomain p'} =
      FarPair.survival Wiener coord p'.J p'.t 2 y := by
  unfold FarPair.survival
  congr 1
  ext w
  constructor
  · intro hw r hr
    have hv := hw (r-p'.t) (tsub_le_tsub_right hr.2 p'.t)
    change y + w (r-p'.t) ∈ p'.J (r-p'.t+p'.t) at hv
    rw [tsub_add_cancel_of_le hr.1] at hv
    exact hv
  · intro hw r hr
    have hv := hw (r+p'.t) (in_cut p' hr)
    rw [add_tsub_cancel_right] at hv
    exact hv

theorem wiener_seed (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') {ν δ : State}
    (he : ν.toMeasure.restrict (p'.J p'.t) = δ.toMeasure.restrict (p'.J p'.t)) :
    (∫ y, Wiener.real {w : PathR | ∀ r ≤ 2-p'.t, (r,y+w r) ∈ elapsedDomain p'}
      ∂ν.toMeasure) =
    ∫ y, survival coord Wiener J ((2-p'.t : ℝ≥0) : ℝ) K q y ∂centered p'.x δ.toMeasure := by
  let G := FarPair.survival Wiener coord p'.J p'.t 2
  have hA : MeasurableSet (p'.J p'.t) := by
    obtain ⟨r,_,_,er⟩ := p'.step p'.t ⟨le_rfl,p'.time⟩
    rw [er]
    exact measurableSet_lt (show Measurable (fun y : ℝ => |y-p'.x|) by fun_prop) measurable_const
  have zero : (p'.J p'.t).indicator G = G := by
    funext y
    by_cases hy : y ∈ p'.J p'.t
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    have hnull : Wiener {z | ∀ r ∈ Icc p'.t 2, y + coord (r-p'.t) z ∈ p'.J r} = 0 := by
      apply measure_mono_null (t:={z | coord 0 z ≠ 0}) _
        (ae_iff.mp Wiener_brownian.eval_zero_ae_eq_zero)
      intro z hz hzero
      have hz' := hz p'.t ⟨le_rfl,p'.time⟩
      simp [hzero,hy] at hz'
    exact (congrArg ENNReal.toReal hnull |>.trans ENNReal.toReal_zero).symm
  have restrict (μ : State) :
      (∫ y, G y ∂μ.toMeasure.restrict (p'.J p'.t)) = ∫ y, G y ∂μ.toMeasure := by
    rw [← integral_indicator hA,zero]
  have ms : Measurable (survival coord Wiener J ((2-p'.t : ℝ≥0) : ℝ) K q) := by
    rw [Wiener_survival Wiener_brownian,windowRow_eq]
    exact iterate_meas Wiener_brownian _
  simp_rw [wiener_test]
  rw [← restrict ν,he,restrict δ,centered,integral_map (show Measurable
    (fun y : ℝ => y-p'.x) from measurable_id.sub measurable_const).aemeasurable
      ms.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (translated_survival hJ hj h coord Wiener))

theorem initial_of_wiener (hJ : 1 ≤ J) (hj : s J ≤ 1/4) (h : DyadicSchedule p')
    {ν : Ω → State}
    (seed : ∀ᵐ w ∂P.restrict p'.cut,
      (ν w).toMeasure.restrict (p'.J p'.t) = (δ w).toMeasure.restrict (p'.J p'.t))
    (mean : ∀ᵐ w ∂P.restrict p'.cut, P[p'.mass 2 | F p'.t] w =
      ∫ y, Wiener.real {z : PathR | ∀ r ≤ 2-p'.t, (r,y+z r) ∈ elapsedDomain p'}
        ∂(ν w).toMeasure) :
    DS5.Cut.InitialMean p' δ coord Wiener J := by
  filter_upwards [seed,mean] with w h₀ h₁
  exact h₁.trans (wiener_seed hJ hj h h₀)

end DS5.Success.V8
#print axioms DS5.Success.V8.wiener_seed
#print axioms DS5.Success.V8.initial_of_wiener
