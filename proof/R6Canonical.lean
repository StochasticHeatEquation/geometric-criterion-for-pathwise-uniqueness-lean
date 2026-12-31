import R6Shift
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv DotCM.Canon
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord WhiteData WhiteLaw)
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} (ν : Measure Unit) [IsProbabilityMeasure ν]

theorem project_record (Q : NoiseSet) (ω : Ω) :
    let R := readPlus W ν (fun _ => ()) (unitCell Q)
    whiteRecord (Canon.driver W ν) (R ω) = edit Q (whiteRecord W ω) := by
  intro R
  exact (congrFun (edit_wire Q) (totalWhite W ω)).symm

theorem project_clock (hξ : 0 < ξ) (hγ : 1/2 ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (Q : NoiseSet) (T : ℝ≥0) (hl : P.map (fun _ => ()) = ν) :
    let R := readPlus W ν (fun _ => ()) (unitCell Q)
    let z := fun ω => r (μ,whiteRecord (Canon.driver W ν) ω)
    let v := leftDensity (Strong.track z)
    let H := Conv.integrand T 1 (amplitude (whole hξ).scheme γ v)
    ∃ (p : Tail.Pred (Canon.history W ν) H)
      (e : ∀ᵐ ω ∂law W ν, Tail.clock 2 0 T H ω ≠ ∞)
      (M : ℝ≥0 → Sample W ν → Conv.Space), Tail.Walsh (Canon.driver W ν) Conv.basis p e M ∧
      (∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal (R ω) z.2 : ℝ) =
        HeatStart.evolve μ z.1 z.2 + M T (R ω) z) ∧
      Tail.Pred F (fun t ω => H t (R ω)) ∧
      ∀ᵐ ω ∂P, Tail.clock 2 0 T (fun t v => H t (R v)) ω ≠ ∞ := by
  intro R z v H
  have hg : Measurable[F 0] (fun _ : Ω => ()) := measurable_const
  have hi := initial_indep W hg
  have mR := readPlus_qmp W ν hg hl hi (unitCell Q)
  have aR := readPlus_at W ν hg hl hi (unitCell Q)
  have sol := Strong.realize_white (Canon.driver W ν) μ (b:=whole hξ) (admissible hγ) hr
  have sw : ClockRoot.WhiteEquation (Canon.driver W ν) (whole hξ).scheme γ μ (Strong.track z) v :=
    ⟨sol.data,sol.equation⟩
  obtain ⟨M,j,hm⟩ := Conv.RootPath.white_mild sw T
  have he := Conv.RootPath.gaussian_clock sw T
  have md : Adapted F (Strong.track (z ∘ R)) :=
    fun t => (sol.data.adapted t).comp (aR t)
  exact ⟨_,_,M,j,(mR.ae hm).mono fun _ e => e.2.2.2,
    Conv.integrand_pred (amplitude_pred (whole hξ).scheme γ
      (SHEUnified.Group22.PathReader.predictable md)) T 1,mR.ae he⟩

end DotCM.Fields
#check @DotCM.Fields.project_record
#print axioms DotCM.Fields.project_record
#check @DotCM.Fields.project_clock
#print axioms DotCM.Fields.project_clock
