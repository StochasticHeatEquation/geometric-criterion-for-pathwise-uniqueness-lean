import Unified.Laplace30.OrderRecords
import Unified.Laplace30.DynamicGrid

/-! One realization for each requested regularization suffices. The
cutoffs and all quantifiers on the L30 r8 side remain unchanged. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
universe u
set_option maxHeartbeats 400000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω} {Y : GridFamily Ω}
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Fixed δ.val} {a : Admissible δ.val γ}

theorem MarkedGrids.r8_reads (h : MarkedGrids N b a Y) (ht : 0 < T)
    (p : MarkedRows N b a U T) : MarkedReads N T Y U := by
  intro μ
  obtain ⟨S,_,hc,hm⟩ := p μ
  obtain ⟨Z,hz,eq⟩ := h.at_start μ T
  refine ⟨S,fun k => ?_⟩
  rw [eq]
  exact (hm k).map fun r => (r.lift hc hz).toRead (NNReal.coe_pos.mpr ht)

theorem forward_r8 {b : Fixed α} {d : Driver P F α}
    (a : Admissible α γ) (ht : 0 < T) (h : Physical d b γ U)
    (r : RemainingPass T U d b a) : ForwardData.{u} γ T b := by
  cases d with
  | white W =>
    change WhiteLocal W b γ T at r
    exact .white W (r.dynkin a ht)
  | @marked δ N =>
    change MarkedRows N b a U T ∧ MarkedLocal N b a T at r
    obtain ⟨Z,hZ⟩ := marked_grids_exist N b a
    exact .marked h (hZ.evolution r.2.dynkin) (hZ.r8_reads ht r.1)

def PhysicalInput (a : Admissible α γ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ ξ₀ A : ℝ, 0 < ξ₀ ∧ 0 < A ∧
    ∀ b : Fixed α, b.ξ ≤ ξ₀ → Icc (-A) A ⊆ b.A → OneRealization.{u} a T b

theorem dynamic_r8 (a : Admissible α γ) (h : PhysicalInput.{u} a) :
    DynamicInput.{u} a := by
  intro T ht
  obtain ⟨ξ,A,hξ,hA,H⟩ := h T ht
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro b hb ha
  obtain ⟨Ω,m,P,ip,F,iF,jF,d,U,p,r⟩ := H b hb ha
  let _ := m
  let _ := ip
  let _ := iF
  let _ := jF
  exact ⟨forward_r8 (d:=d) a ht p r,all_dual b a T⟩

theorem separated_r8 (a : Admissible α γ) (h : PhysicalInput.{u} a) :
    Mesh.SeparatedPass.{u} α γ :=
  DynamicInput.separated a (dynamic_r8 a h)

end Unified.Laplace30.DualOrder
