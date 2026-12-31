import Group07.PlaneMap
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

/-- Two bounded predictable multipliers on a single cell. -/
structure DuoCell (F : Filtration ℝ≥0 m) (T : ℕ) where
  s : ℝ≥0
  S : Set Plane
  ms : MeasurableSet S
  fs : planeArea S ≠ ∞
  hs : ∀ p ∈ S, (s:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)
  β : Bool → Ω → H T
  known : ∀ i, Measurable[F s] (β i)
  bd : ∀ i, ∃ L : ℝ, ∀ ω, ‖β i ω‖ ≤ L

namespace DuoCell

variable (c d : DuoCell F T)
def col (i : Bool) : BCell F T :=
  ⟨c.s,c.S,c.ms,c.fs,c.hs,c.β i,c.known i,c.bd i⟩

def cut (A : Set Plane) (mA : MeasurableSet A) : DuoCell F T :=
  { c with
    S := c.S \ A
    ms := c.ms.diff mA
    fs := ne_top_of_le_ne_top c.fs (measure_mono sdiff_subset)
    hs := fun p hp => c.hs p hp.1 }

def part (A : Set Plane) (mA : MeasurableSet A) : DuoCell F T :=
  { c with
    S := c.S ∩ A
    ms := c.ms.inter mA
    fs := ne_top_of_le_ne_top c.fs (measure_mono inter_subset_left)
    hs := fun p hp => c.hs p hp.1 }

def merge : DuoCell F T where
  s := max c.s d.s
  S := c.S ∩ d.S
  ms := c.ms.inter d.ms
  fs := ne_top_of_le_ne_top c.fs (measure_mono inter_subset_left)
  hs := ((c.col true).merge (d.col true)).hs
  β := fun i ω => c.β i ω + d.β i ω
  known := fun i => ((c.col i).merge (d.col i)).known
  bd := fun i => ((c.col i).merge (d.col i)).bd

def embed (b : BCell F T) (j : Bool) : DuoCell F T where
  s := b.s
  S := b.S
  ms := b.ms
  fs := b.fs
  hs := b.hs
  β := fun i => if i = j then b.β else (b.scale 0).β
  known := by
    intro i
    split
    · exact b.known
    · exact (b.scale 0).known
  bd := by
    intro i
    split
    · exact b.bd
    · exact (b.scale 0).bd

variable [IsProbabilityMeasure P] (D : PlaneNoise P F k)

def act (i : Bool) : CellPair P T := (c.col i).act D

theorem act_split (A : Set Plane) (mA : MeasurableSet A) :
    c.act D = (c.cut A mA).act D + (c.part A mA).act D :=
  funext fun i => (c.col i).act_split D A mA

theorem act_merge :
    (c.merge d).act D = (c.part d.S d.ms).act D + (d.part c.S c.ms).act D :=
  funext fun i => (c.col i).act_merge (d.col i) D

theorem act_embed (b : BCell F T) (j i : Bool) :
    (embed b j).act D i = if i = j then b.act D else 0 := by
  by_cases h : i = j
  · have he : (embed b j).col i = b := by simp [embed,col,h]
    rw [act,he,ite_eq_left h]
  · have he : (embed b j).col i = b.scale 0 := by simp [embed,col,h, BCell.scale]
    rw [act,he,b.act_scale D,zero_smul,ite_eq_right h]

end DuoCell

variable [IsProbabilityMeasure P] {D : PlaneNoise P F k} {s : ℝ≥0}
  {R : Set Plane} {p : (Bool → CellPair P T)}

/-- Finite disjoint cells, ordered by the time at which the coefficient is known. -/
inductive DuoRow (D : PlaneNoise P F k) (T : ℕ) : ℝ≥0 → Set Plane → (Bool → CellPair P T) → Prop where
  | nil : DuoRow D T 0 ∅ 0
  | push {s : ℝ≥0} {R : Set Plane} {p : (Bool → CellPair P T)} (c : DuoCell F T)
      (prev : DuoRow D T s R p) (ht : s ≤ c.s) (hd : Disjoint R c.S) :
      DuoRow D T c.s (R ∪ c.S) (p + c.act D)

namespace DuoRow


theorem paired (h : DuoRow D T s R p) :
    PairedCells D T s R (fun i => (p i).1) (fun i => (p i).2) := by
  induction h with
  | nil => exact .zero
  | @push t A q c _ ht hd ih =>
    let B := fun i => ((c.col i).beta_mem (P:=P)).toLp _
    have eb (i) : ⇑(B i) =ᵐ[P] c.β i := ((c.col i).beta_mem (P:=P)).coeFn_toLp
    refine PairedCells.add (B:=B) (Z:=fun i => (c.act D i).2) ih ht c.ms c.fs c.hs hd
      (fun i => ⟨c.β i,c.known i,(eb i).symm⟩) ?_ ?_
    · intro i
      have ee : ∀ᵐ p ∂P.prod (Clock.spaceTime T), B i p.1 = c.β i p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (eb i)
      filter_upwards [Lp.coeFn_add (q i).1 ((c.col i).act D).1,(c.col i).in_ae D,ee]
        with z he h1 h2
      rw [Pi.add_apply,Prod.fst_add,DuoCell.act,he,Pi.add_apply,h1,h2,add_comm]
      rfl
    · intro i
      filter_upwards [(c.col i).out_ae D,eb i] with ω ho he
      rw [DuoCell.act,ho,he]
      rfl

theorem insert_free (h : DuoRow D T s R p) (c : DuoCell F T) (hd : Disjoint R c.S) :
    DuoRow D T (max s c.s) (R ∪ c.S) (p + c.act D) := by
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
theorem insert_cell (h : DuoRow D T s R p) (c : DuoCell F T) :
    ∃ t, DuoRow D T t (R ∪ c.S) (p + c.act D) := by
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
      simp only [u,w,e,DuoCell.cut,DuoCell.merge,mem_union,Set.mem_sdiff,mem_inter_iff]
      tauto
    have hv : q + d.act D + c.act D = q + u.act D + w.act D + e.act D := by
      rw [show e = c.merge d from rfl,c.act_merge d D,c.act_split D d.S d.ms,
        d.act_split D c.S c.ms]
      unfold u w
      ac_rfl
    rw [hs,hv]
    exact ⟨_,(hu.insert_free w hw).insert_free e he⟩

theorem plus {t : ℝ≥0} {A : Set Plane} {q : (Bool → CellPair P T)}
    (h : DuoRow D T s R p) (h' : DuoRow D T t A q) :
    ∃ u W, DuoRow D T u W (p+q) := by
  induction h' with
  | nil => rw [add_zero]; exact ⟨_,_,h⟩
  | push c _ _ _ ih =>
    obtain ⟨_,_,hu⟩ := ih
    obtain ⟨_,hw⟩ := hu.insert_cell c
    rw [← add_assoc]
    exact ⟨_,_,hw⟩


end DuoRow

theorem CellRow.embed {q : CellPair P T} (h : CellRow D T s R q) (j : Bool) :
    DuoRow D T s R (fun i => if i = j then q else 0) := by
  induction h with
  | nil =>
    have h0 : (fun i : Bool => if i = j then (0 : CellPair P T) else 0) = 0 := by
      ext i <;> simp
    rw [h0]
    exact .nil
  | @push t A q c _ ht hd ih =>
    have he : (fun i : Bool => if i = j then q + c.act D else 0) =
        (fun i : Bool => if i = j then q else 0) + (DuoCell.embed c j).act D := by
      funext i
      rw [Pi.add_apply,DuoCell.act_embed]
      split <;> simp
    rw [he]
    exact DuoRow.push (DuoCell.embed c j) ih ht hd

/-- A simultaneous disjoint refinement of any two sums, with the original
input and output retained in both columns. -/
theorem cellGraph_paired {x y : CellPair P T} (hx : x ∈ cellGraph D T) (hy : y ∈ cellGraph D T) :
    ∃ s R, PairedCells D T s R
      (fun i => if i then x.1 else y.1) (fun i => if i then x.2 else y.2) := by
  obtain ⟨_,_,h1⟩ := hx
  obtain ⟨_,_,h2⟩ := hy
  obtain ⟨s,R,h⟩ := (h1.embed true).plus (h2.embed false)
  have he : (fun i : Bool => if i = true then x else 0) +
      (fun i : Bool => if i = false then y else 0) = (fun i : Bool => if i then x else y) := by
    funext i
    cases i <;> simp
  rw [he] at h
  refine ⟨s,R,?_⟩
  have hfst : (fun i : Bool => if i then x.1 else y.1) =
      (fun i : Bool => (if i then x else y).1) := by funext i; cases i <;> rfl
  have hsnd : (fun i : Bool => if i then x.2 else y.2) =
      (fun i : Bool => (if i then x else y).2) := by funext i; cases i <;> rfl
  rw [hfst,hsnd]
  exact h.paired

theorem PlaneNoise.common_grids (D : PlaneNoise P F k) (hk : 0 < k)
    (J : ℕ → D.cellDomain T) :
    CommonGrids D T (fun i => (J i).val) (fun i => D.finiteSum T hk (J i)) :=
  fun i j => cellGraph_paired (D.cellValue_mem (J i)) (D.cellValue_mem (J j))

end SHEUnified.K2

#check SHEUnified.K2.DuoRow.paired
#print axioms SHEUnified.K2.DuoRow.paired
#check SHEUnified.K2.DuoRow.insert_cell
#print axioms SHEUnified.K2.DuoRow.insert_cell
#check SHEUnified.K2.CellRow.embed
#print axioms SHEUnified.K2.CellRow.embed
#check SHEUnified.K2.cellGraph_paired
#print axioms SHEUnified.K2.cellGraph_paired
#check SHEUnified.K2.PlaneNoise.common_grids
#print axioms SHEUnified.K2.PlaneNoise.common_grids
