import Unified.Laplace30.OrderWhiteActual

/-! Realize the grid and continuum reader on a common physical input.
Only the limit of each determining probe is changed by pathwise uniqueness. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed Reader)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray)
universe u
set_option maxHeartbeats 520000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U V : State → Paths.Process Ω} {Y : GridFamily Ω}
    {d : Driver P F α} {b : Fixed α}

theorem GridPass.versions (h : GridPass P U T Y)
    (p : Physical d b γ U) (q : Physical d b γ V) : GridPass P V T Y := by
  refine ⟨h.positive,h.measurable,?_⟩
  intro μ j
  obtain ⟨u,hu⟩ := p μ
  obtain ⟨v,hv⟩ := q μ
  have e := Local16.Strong.pathwise_unique (d:=d) (b:=b) hu hv
  exact (h.probes μ j).congr (fun _ => Filter.EventuallyEq.rfl)
    (e.mono fun _ he => congrArg (Theory12.observe (Theory12.probe j)) (he.1 T))

theorem physical_record (d : Driver P F α) (b : Fixed α) (ok : Admissible α γ) :
    ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (f : Reader A) (a : Ω → A),
      Measurable f ∧ MeasurePreserving a P ρ ∧ Physical d b γ (onRecord f a) := by
  cases d with
  | white W =>
    obtain ⟨ρ,_,_,_,f,hf,_,all⟩ := Local16.Strong.white_on_every_input.{u} b ok
    exact ⟨_,_,ρ,f,whiteRecord W,hf.measurable,(all W).1,
      fun μ => ⟨leftDensity _,((all W).2 μ).1⟩⟩
  | @marked δ N =>
    obtain ⟨ρ,_,_,_,f,hf,_,all⟩ := Local16.Strong.marked_on_every_input.{u} δ b ok
    exact ⟨_,_,ρ,f,fullArray N .all,hf.measurable,(all N).1,
      fun μ => ⟨leftDensity _,((all N).2 μ).1⟩⟩

def OneRealization (a : Admissible α γ) (T : ℝ≥0) (b : Fixed α) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (d : Driver P F α) (U : State → Paths.Process Ω), Physical d b γ U ∧
      RemainingPass T U d b a

theorem record_pass (ok : Admissible α γ)
    (h : ∀ (b : Fixed α) (s : ℝ≥0), 0 < s → OneRealization.{u} ok s b) :
    ∀ (b : Fixed α) (s : ℝ≥0), 0 < s →
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 m) (_ : G.IsComplete Q) (_ : G.IsRightContinuous)
      (D : ClockRoot.Driver Q G α) (A : Type) (_ : MeasurableSpace A)
      (ρ : Measure A) (f : Reader A) (a : Ω → A) (Y : GridFamily Ω),
      Measurable f ∧ MeasurePreserving a Q ρ ∧ Physical D b γ (onRecord f a) ∧
      GridPass Q (onRecord f a) s Y ∧ GridComparison Q b ok.lower ok.upper ok.power ok.sub s Y := by
  intro b s hs
  obtain ⟨Ω,m,Q,ip,G,iG,jG,D,U,p,r⟩ := h b s hs
  let _ := m
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨v,w⟩ := pass_inputs (d:=D) ok hs p r
  obtain ⟨Y,y,z⟩ := realize_grid hs v w
  obtain ⟨A,mA,ρ,f,a,hf,ha,q⟩ := physical_record D b ok
  exact ⟨Ω,m,Q,ip,G,iG,jG,D,A,mA,ρ,f,a,Y,hf,ha,q,(y.pass z).versions (d:=D) p q,
    y.compare ok hs (all_dual b ok s)⟩

end Unified.Laplace30.DualOrder
