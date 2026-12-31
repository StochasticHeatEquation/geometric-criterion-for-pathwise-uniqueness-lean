import CMSourcePair
import CMStableEquation
import CMTrialArray

/-! The only sampled coefficient here is the predictable left density
of the actual ordinary B106 reader at the physical point. An event
with zero weight contributes no relative source. -/
noncomputable section
set_option maxHeartbeats 420000
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}

open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Gaussian SheTheorem

def ordinaryAt (r : Strong.Reader MarkedData) (μ : Strong.State)
    (w : MarkedData → ℝ) (h : ℝ≥0) (k : ℝ) (p : Ω × Point) : ℝ :=
  let X := fun t ω => atState r μ t (fullArray N .all ω)
  if 0 < w (fullArray N .all p.1) then
    (h:ℝ)^(-k) * (leftDensity X p.2.1 p.1 p.2.2.1 : ℝ)
  else 0

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem ordinary_nonneg (r : Strong.Reader MarkedData) (μ : Strong.State)
    (w : MarkedData → ℝ) (h : ℝ≥0) (k : ℝ) (p : Ω × Point) :
    0 ≤ ordinaryAt N r μ w h k p := by
  dsimp only [ordinaryAt]
  split <;> positivity

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem read_point {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) :
    Measurable (fun p : Ω × Point => (u p.2.1 p.1 p.2.2.1 : ℝ)) := by
  have h1 : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have h2 : Measurable (fun p : Ω × Point => ((p.2.1,p.1),p.2.2.1)) :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd.fst
  exact (h1.comp h2).coe_nnreal_real

omit [IsProbabilityMeasure ρ] in
theorem ordinary_meas (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (mw : Measurable[markPast N s] w) (h : ℝ≥0) (k : ℝ) :
    Measurable (ordinaryAt N r μ w h k) := by
  have hx := Strong.realize_marked N μ (b:=b) ha hr
  have mv := read_point hx.data.predictable
  have hw := (mw.mono (markPast_le N s) le_rfl).comp (fullArray_meas_filtered N .all)
  have hw' : Measurable (fun p : Ω × Point => w (fullArray N .all p.1)) :=
    hw.comp measurable_fst
  exact Measurable.ite (measurableSet_lt measurable_const hw')
    ((measurable_const (a:=((h:ℝ)^(-k)))).mul mv) measurable_const

end DotCM.Gate
#check @DotCM.Gate.ordinary_nonneg
#print axioms DotCM.Gate.ordinary_nonneg
#check @DotCM.Gate.read_point
#print axioms DotCM.Gate.read_point
#check @DotCM.Gate.ordinary_meas
#print axioms DotCM.Gate.ordinary_meas
