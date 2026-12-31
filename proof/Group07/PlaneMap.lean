import Group07.CellSort
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

variable [IsProbabilityMeasure P] (D : PlaneNoise P F k)

namespace PlaneNoise

/-- Domain of the finite sums, determined by the cells of D. -/
def cellDomain (T : ℕ) : Submodule ℝ (Lp (H T) 2 (P.prod (Clock.spaceTime T))) where
  carrier := {f | ∃ U, (f,U) ∈ cellGraph D T}
  zero_mem' := ⟨0,(cellGraph D T).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(cellGraph D T).add_mem hu hv⟩
  smul_mem' := by
    rintro r _ ⟨u,hu⟩
    exact ⟨r • u,(cellGraph D T).smul_mem r hu⟩

theorem domain_blocks (T : ℕ) : HasBlocks P F T (D.cellDomain T) := by
  intro s U hu S ms fs hs b
  have mh : MeasurableSet (U ×ˢ S) := (show MeasurableSet U from F.le s _ hu).prod ms
  have fh : P.prod (Clock.spaceTime T) (U ×ˢ S) ≠ ∞ := by
    rw [Measure.prod_prod,area_on_strip ms hs]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) fs
  let c : BCell F T :=
    ⟨s,S,ms,fs,hs,U.indicator (fun _ => b),measurable_const.indicator hu,
      ⟨‖b‖,fun ω => by by_cases hw : ω ∈ U <;> simp [hw]⟩⟩
  have e : indicatorConstLp 2 mh fh b = (c.act D).1 := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=mh) (hμs:=fh) (c:=b),
      c.in_ae D] with p h1 h2
    rw [h1,h2]
    by_cases h : p.1 ∈ U <;> by_cases h' : p.2 ∈ S <;> simp [BCell.input,c,indicator,h,h']
  refine ⟨mh,fh,?_⟩
  rw [e]
  have hcell : CellRow D T c.s (∅ ∪ c.S) (0 + c.act D) := .push c .nil bot_le (by simp)
  rw [zero_add] at hcell
  exact ⟨(c.act D).2,_,_,hcell⟩

theorem has_value (x : D.cellDomain T) : ∃ U, (x.val,U) ∈ cellGraph D T := x.property

def cellValue (x : D.cellDomain T) : Lp (H T) 2 P :=
  (D.has_value x).choose

theorem cellValue_mem (x : D.cellDomain T) :
    (x.val,D.cellValue x) ∈ cellGraph D T := (D.has_value x).choose_spec

def finiteSum (T : ℕ) (hk : 0 < k) : D.cellDomain T →ₗ[ℝ] Lp (H T) 2 P where
  toFun := D.cellValue
  map_add' x y := cellGraph_unique hk (D.cellValue_mem (x+y))
    ((cellGraph D T).add_mem (D.cellValue_mem x) (D.cellValue_mem y)) rfl
  map_smul' r x := cellGraph_unique hk (D.cellValue_mem (r • x))
    ((cellGraph D T).smul_mem r (D.cellValue_mem x)) rfl

/-- A concrete finite compensated integral. No integration operation
or common refinement is supplied by the caller. -/
def elementaryMap (T : ℕ) (hk : 0 < k) : ElementaryMap D T where
  dom := D.cellDomain T
  blocks := D.domain_blocks T
  sum := D.finiteSum T hk
  repr := fun x => cellGraph_ordered (D.cellValue_mem x)

theorem finiteSum_act (hk : 0 < k) (c : BCell F T) :
    ∃ x : D.cellDomain T, x.val = (c.act D).1 ∧ D.finiteSum T hk x = (c.act D).2 := by
  have hcell : CellRow D T c.s (∅ ∪ c.S) (0 + c.act D) := .push c .nil bot_le (by simp)
  rw [zero_add] at hcell
  have hp : c.act D ∈ cellGraph D T := ⟨_,_,hcell⟩
  let x : D.cellDomain T := ⟨(c.act D).1,(c.act D).2,hp⟩
  exact ⟨x,rfl,cellGraph_unique hk (D.cellValue_mem x) hp rfl⟩

end PlaneNoise

end SHEUnified.K2

#check SHEUnified.K2.PlaneNoise.domain_blocks
#print axioms SHEUnified.K2.PlaneNoise.domain_blocks
#check SHEUnified.K2.PlaneNoise.has_value
#print axioms SHEUnified.K2.PlaneNoise.has_value
#check SHEUnified.K2.PlaneNoise.cellValue_mem
#print axioms SHEUnified.K2.PlaneNoise.cellValue_mem
#check SHEUnified.K2.PlaneNoise.finiteSum_act
#print axioms SHEUnified.K2.PlaneNoise.finiteSum_act
