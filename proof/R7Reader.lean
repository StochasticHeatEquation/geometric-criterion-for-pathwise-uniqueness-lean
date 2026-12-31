import R7Effect
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)


def upperReader (r : Strong.Reader MarkedData) (μ : Strong.State)
    (L : Set MarkedData) (T : MarkedData → MarkedData) :=
  fun ω => r (μ,Gate.oneWay L T (fullArray N .all ω))

def standardReader (α : Stable.Index) (r : Strong.Reader MarkedData) (μ : Strong.State) :=
  fun ω => r (μ,fullArray (driver α) .all ω)

theorem upper_predictable (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    Paths.PredictableField F.predictable (leftDensity (Strong.track (upperReader N r μ L T))) := by
  apply SHEUnified.Group22.PathReader.predictable
  intro t
  exact ((Gate.state_known N (b:=b) ha hr μ t).comp (Gate.upward_known N p t)).comp
    (Gate.mark_known N t)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem reader_eq (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    ∀ᵐ ω ∂P, standardReader α r μ (picked N s hh x hc ω) = upperReader N r μ L T ω := by
  filter_upwards [picked_record N (b:=b) ha hr p] with ω hω
  exact congrArg (fun e => r (μ,e)) hω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem amplitude_eq (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    let u := leftDensity (Strong.track (standardReader α r μ))
    let v := leftDensity (Strong.track (upperReader N r μ L T))
    ∀ᵐ ω ∂P, ∀ d y, amplitude b.scheme γ u d (picked N s hh x hc ω) y =
      amplitude b.scheme γ v d ω y := by
  intro u v
  filter_upwards [reader_eq N (b:=b) ha hr p] with ω e d y
  have h : u d (picked N s hh x hc ω) y = v d ω y :=
    congrArg (fun z : Strong.Cad => SHEUnified.Group22.PathReader.fromPath d z.val y) e
  simp only [amplitude,h]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem upper_clock (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0) :
    let v := leftDensity (Strong.track (upperReader N r μ L T))
    ∀ᵐ ω ∂P, Tail.clock α.val 0 t (Conv.integrand t 1 (amplitude b.scheme γ v)) ω ≠ ∞ := by
  intro v
  let z := standardReader α r μ
  let u := leftDensity (Strong.track z)
  have sol := Strong.realize_marked (driver α) μ (b:=b) ha hr
  have eq : ClockRoot.MarkedEquation (driver α) b.scheme γ μ (Strong.track z) u :=
    ⟨sol.data,sol.equation⟩
  have h := Conv.RootPath.stable_clock eq t
  filter_upwards [picked_ae N s hh x hc h,amplitude_eq N (b:=b) ha hr p] with ω hw e
  simpa only [Tail.clock,Conv.integrand,u,z,e] using hw

end DotCM.Fields
#check @DotCM.Fields.upper_predictable
#print axioms DotCM.Fields.upper_predictable
#check @DotCM.Fields.reader_eq
#print axioms DotCM.Fields.reader_eq
#check @DotCM.Fields.amplitude_eq
#print axioms DotCM.Fields.amplitude_eq
#check @DotCM.Fields.upper_clock
#print axioms DotCM.Fields.upper_clock
