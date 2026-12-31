import Group07.CellAction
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

variable [IsProbabilityMeasure P] {D : PlaneNoise P F k} {s : ℝ≥0}
  {R : Set Plane} {p : CellPair P T}

/-- Finite disjoint cells, ordered by the time at which the coefficient is known. -/
inductive CellRow (D : PlaneNoise P F k) (T : ℕ) : ℝ≥0 → Set Plane → CellPair P T → Prop where
  | nil : CellRow D T 0 ∅ 0
  | push {s : ℝ≥0} {R : Set Plane} {p : CellPair P T} (c : BCell F T)
      (prev : CellRow D T s R p) (ht : s ≤ c.s) (hd : Disjoint R c.S) :
      CellRow D T c.s (R ∪ c.S) (p + c.act D)

namespace CellRow

theorem ordered (h : CellRow D T s R p) : OrderedCells D T s R p.1 p.2 := by
  induction h with
  | nil => exact .zero
  | @push t A q c _ ht hd ih =>
    let B := (c.beta_mem (P:=P)).toLp _
    have eb : ⇑B =ᵐ[P] c.β := (c.beta_mem (P:=P)).coeFn_toLp
    refine OrderedCells.add (B:=B) (Z:=(c.act D).2) ih ht c.ms c.fs c.hs hd
      ⟨c.β,c.known,eb.symm⟩ ?_ ?_
    · have ee : ∀ᵐ p ∂P.prod (Clock.spaceTime T), B p.1 = c.β p.1 :=
        Measure.quasiMeasurePreserving_fst.ae eb
      filter_upwards [Lp.coeFn_add q.1 (c.act D).1,c.in_ae D,ee] with z he h1 h2
      rw [Prod.fst_add,he,Pi.add_apply,h1,h2,add_comm]
      rfl
    · filter_upwards [c.out_ae D,eb] with ω ho he
      rw [ho,he]
      rfl

theorem insert_free (h : CellRow D T s R p) (c : BCell F T) (hd : Disjoint R c.S) :
    CellRow D T (max s c.s) (R ∪ c.S) (p + c.act D) := by
  induction h with
  | nil =>
    rw [max_eq_right (show (0:ℝ≥0) ≤ c.s from bot_le)]
    exact push c nil bot_le hd
  | @push t A q d prev ht hdis ih =>
    rcases le_total d.s c.s with hc|hc
    · rw [max_eq_right hc]
      exact push c (push d prev ht hdis) hc hd
    · rw [max_eq_left hc,union_right_comm,add_right_comm]
      refine push d (ih (hd.mono_left subset_union_left)) (max_le ht hc) ?_
      exact disjoint_union_left.mpr ⟨hdis,(hd.mono_left subset_union_right).symm⟩

/-- Split both cells at the overlap, then insert their sum on that overlap
at the larger of the two left endpoints. -/
theorem insert_cell (h : CellRow D T s R p) (c : BCell F T) :
    ∃ t, CellRow D T t (R ∪ c.S) (p + c.act D) := by
  induction h generalizing c with
  | nil => exact ⟨_, push c nil bot_le (by simp)⟩
  | @push t A q d prev ht hd ih =>
    let u := c.cut d.S d.ms
    let w := d.cut c.S c.ms
    let e := c.merge d
    obtain ⟨_,hu⟩ := ih u
    have hw : Disjoint (A ∪ u.S) w.S := by
      refine disjoint_union_left.mpr ⟨hd.mono_right (fun _ h => h.1),?_⟩
      exact Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
    have he : Disjoint ((A ∪ u.S) ∪ w.S) e.S := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd.mono_right
        (fun _ h => h.2),?_⟩,?_⟩
      · exact Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
      · exact Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
    have hs : (A ∪ d.S) ∪ c.S = ((A ∪ u.S) ∪ w.S) ∪ e.S := by
      ext z
      simp only [u,w,e,BCell.cut,BCell.merge,mem_union,Set.mem_sdiff,mem_inter_iff]
      tauto
    have hv : q + d.act D + c.act D = q + u.act D + w.act D + e.act D := by
      rw [show e = c.merge d from rfl,c.act_merge d D,c.act_split D d.S d.ms,
        d.act_split D c.S c.ms]
      unfold u w
      ac_rfl
    rw [hs,hv]
    exact ⟨_,(hu.insert_free w hw).insert_free e he⟩

theorem plus {t : ℝ≥0} {A : Set Plane} {q : CellPair P T}
    (h : CellRow D T s R p) (h' : CellRow D T t A q) :
    ∃ u W, CellRow D T u W (p+q) := by
  induction h' with
  | nil => rw [add_zero]; exact ⟨_,_,h⟩
  | push c _ _ _ ih =>
    obtain ⟨_,_,hu⟩ := ih
    obtain ⟨_,hw⟩ := hu.insert_cell c
    rw [← add_assoc]
    exact ⟨_,_,hw⟩

theorem scaled (h : CellRow D T s R p) (r : ℝ) : CellRow D T s R (r • p) := by
  induction h with
  | nil => rw [smul_zero]; exact nil
  | push c _ ht hd ih =>
    rw [smul_add,← c.act_scale D r]
    exact push (c.scale r) ih ht hd

end CellRow

/-- The graph is built from actual finite sums on the given counting measure. -/
def cellGraph (D : PlaneNoise P F k) (T : ℕ) : Submodule ℝ (CellPair P T) where
  carrier := {p | ∃ s R, CellRow D T s R p}
  zero_mem' := ⟨_,_,CellRow.nil⟩
  add_mem' := by
    rintro _ _ ⟨_,_,h⟩ ⟨_,_,h'⟩
    exact h.plus h'
  smul_mem' := by
    rintro r _ ⟨_,_,h⟩
    exact ⟨_,_,h.scaled r⟩

theorem cellGraph_ordered (h : p ∈ cellGraph D T) :
    ∃ s R, OrderedCells D T s R p.1 p.2 := by
  obtain ⟨_,_,u⟩ := h
  exact ⟨_,_,u.ordered⟩

theorem cellGraph_unique (hk : 0 < k) {q : CellPair P T} (hp : p ∈ cellGraph D T)
    (hq : q ∈ cellGraph D T) (he : p.1 = q.1) : p.2 = q.2 := by
  obtain ⟨_,_,h⟩ := cellGraph_ordered ((cellGraph D T).sub_mem hp hq)
  have e := (cells_moments (of_countSum hk
    (simple_count_sum hk (ordered_to_simple h).1))).2
  exact sub_eq_zero.mp (by simpa [he] using e)

end SHEUnified.K2

#check SHEUnified.K2.CellRow.ordered
#print axioms SHEUnified.K2.CellRow.ordered
#check SHEUnified.K2.CellRow.insert_free
#print axioms SHEUnified.K2.CellRow.insert_free
#check SHEUnified.K2.CellRow.insert_cell
#print axioms SHEUnified.K2.CellRow.insert_cell
#check SHEUnified.K2.CellRow.plus
#print axioms SHEUnified.K2.CellRow.plus
#check SHEUnified.K2.CellRow.scaled
#print axioms SHEUnified.K2.CellRow.scaled
#check SHEUnified.K2.cellGraph_ordered
#print axioms SHEUnified.K2.cellGraph_ordered
#check SHEUnified.K2.cellGraph_unique
#print axioms SHEUnified.K2.cellGraph_unique
