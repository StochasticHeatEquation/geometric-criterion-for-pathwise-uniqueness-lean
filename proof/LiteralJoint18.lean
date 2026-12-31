import TwoSigns18

/- The original signed tests, including the common drop-flag and actual
   integer pair reader. No conditions on packed coordinates 2 and 3. -/
noncomputable section
namespace L18Finite
open Unified.Theory06 Unified.Theory07 Unified.Local19
open SHEUnified.Group24 SHEUnified.R1 MeasureTheory Finset
open CertConversion CertBoxes CertLiteral CertOrdered CertPaper CertAmp
open L29Dual (Band IRow Ref P Reads reads_ok chain choose_panel P5 packed leaf_units)
open L29Rows (IntegerRow)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable (D : List Band) (base : List IntegerRow)
structure LineData (d : Bool) (r : IRow) where
  events : List (Ref D base)
  neg : ∀ j ∈ [13,14], r j < 0
  read : Reads D base d r 0 1 events

structure GroupData (n : ℕ) (A : Tensor) where
  drop : Bool
  flag : drop = true ↔ ∃ k ≤ n, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4
  payload : ∀ k : Fin (n+1), ∀ i j : Fin 2, LineData D base drop (A k i j)

inductive Nodes : Tensor → List Token → Type where
  | full {A} : GroupData D base 21 A → Nodes A (.full :: terminal (lines 21 A))
  | chord {A} : GroupData D base 1 (lifted A) → Nodes A (.chord :: terminal (lines 1 (lifted A)))
  | split {A l r} : Nodes (halfLo A) l → Nodes (halfHi A) r →
      Nodes A (.split :: (l ++ r))

inductive EndData : Tensor → List Token → Type where
  | maximum {A d} : (d = true ↔ 0 ≤ greatest A 4) →
      LineData D base d (greatest A) →
      EndData A (.maximum :: terminal [greatest A])
  | other {A t} : Nodes D base A t → EndData A t

def Contents : Branch Token → Type
  | .panel p a => EndData D base (CertStream.tensor p) a
  | .split _ l r => Contents l × Contents r

structure Local (angles : L29Rows.Angles) (bands : List Band) (T : TableArray ℤ) (i : Fin 35) where
  base : List IntegerRow
  specs : ∀ k : Fin base.length, L29Rows.IndexedRow angles (L29Rows.bottom i)
    (L29Rows.top i) (base.get k)
  localBox : CertDisc.LocalBox (box i)
  trees : Panels → Branch Token
  controls : ControlTest localBox T trees
  payload : ∀ q, Contents bands base (trees q)

structure JointRecord where
  table : TableArray ℤ
  tablePass : TableTest table
  angles : L29Rows.Angles
  bands : List Band
  boxes : ∀ i : Fin 35, Local angles bands table i


variable {D base} {n : ℝ → ℝ} {β : ℝ}
variable (hy : Bounds (R7Support.vec n β)) (ok : L29Dual.Valid n β base)
include hy ok in
theorem line {d r} (l : LineData D base d r) :
    PaperTested (R7Support.vec n β) d (L29Dual.cast r) := by
  have neg (i : ℕ) (hi : i ∈ [13,14]) : L29Dual.cast r i < 0 := by
    unfold L29Dual.cast
    exact_mod_cast l.neg i hi
  exact ⟨⟨neg 13 (by decide),neg 14 (by decide)⟩,chain hy ok (reads_ok l.read)⟩

include hy ok in
theorem group {m A} (g : GroupData D base m A) :
    PaperGroup (R7Support.vec n β) m A := by
  refine ⟨g.drop,g.flag,?_⟩
  intro k hk i hi j hj
  exact line hy ok (g.payload ⟨k,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩)

include hy ok in
theorem nodes {A ts} (g : Nodes D base A ts) : PaperAmplitude (R7Support.vec n β) A := by
  induction g with
  | full h => exact .full (group hy ok h)
  | @chord A h =>
    refine .chord ?_ (group hy ok h)
    intro i _ j _ c _ k hk
    exact Legacy.chord_bound (fun l => A l i j c) (by decide : 0 < 21) hk
  | split _ _ l r => exact .bisect l r

include hy ok in
theorem endpoint {A ts} (g : EndData D base A ts) :
    PaperAmplitude (R7Support.vec n β) A := by
  cases g with
  | maximum e g =>
    refine .maximum (r := greatest A) ?_ e (line hy ok g)
    intro k hk i hi j hj c _
    exact Finset.le_sup' (fun t : Idx => A t.1 t.2.1 t.2.2 c)
      (Finset.mem_univ (⟨k,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩))
  | other s => exact nodes hy ok s

include hy ok in
theorem linked {k m T} {b : Branch Token}
    (h : CertOrdered.check k m T b) (g : Contents D base b) :
    CertStream.Read (fun A _ => PaperAmplitude (R7Support.vec n β) A)
      k m T (events b) (tree b) := by
  induction b generalizing T with
  | panel p a => exact .terminal T p a h (endpoint hy ok g)
  | split d l r il ir =>
    rw [CertOrdered.check] at h
    rw [Contents] at g
    exact .fork T d _ _ _ _ (il h.1 g.1) (ir h.2 g.2)

theorem checked_packet {T : TableArray ℤ} {a : L29Rows.Angles} {i : Fin 35} (b : Local a D T i)
    (q : CertPaper.Panels) :
    ∃ T, CertOrdered.check (b.localBox.U.n-1) (b.localBox.V.n-1) T (b.trees q) := by
  obtain ⟨m,h0,hp⟩ := b.controls
  cases q with
  | none => exact ⟨_,h0⟩
  | some k =>
    obtain ⟨g,r,rfl⟩ := CertBatch.all55 k
    exact ⟨_,hp g r⟩

theorem cert_dual (r : JointRecord) (i : Fin 35)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β) (hp : (2-β)*x+β ≤ 1)
    (hv : UnitPt v) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    P (box i) x β v 19 < 0 ∧ P (box i) x β v 20 < 0 ∧
    (∑ j ∈ range 19, P (box i) x β v j * R7Support.vec n β j) ≤ -(1/2^28) := by
  let b := r.boxes i
  obtain ⟨bounds,baseok⟩ := L29Rows.cert_support_exact i.isLt b.base (by
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
    exact L29Rows.to_exact (b.specs k)) hn hm
    (β := β) (by unfold L29Rows.bottom; linarith [h.2.2.1])
    (by unfold L29Rows.top; linarith [h.2.2.2])
  obtain ⟨q,hq,ht⟩ := choose_panel v hv
  obtain ⟨⟨A,u,w,leaf⟩,major⟩ := CertPaper.controls i.isLt b.localBox r.tablePass b.trees
    b.controls h q hq
  obtain ⟨T,hcheck⟩ := checked_packet b q
  obtain ⟨_,_,_,_,_,cert,_⟩ := CertStream.payload (linked bounds baseok hcheck (b.payload q)) leaf
  obtain ⟨hu,hw⟩ := leaf_units leaf
  have result := Paperdual cert bounds ht hu hw (P5 i h hp hv) (by
    intro j hj
    have hh := major A u w leaf j hj
    change packed (box i) x β v j + (if j = 0 then 1/2^28 else 0)
      ≤ poly A (unitV q v) u w j / 2^38 at hh
    split_ifs at hh ⊢ <;> linarith only [hh])
  refine ⟨result.1,result.2.1,?_⟩
  refine le_trans (le_of_eq ?_) result.2.2
  unfold dot
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [P,ite_eq_right (show j ≠ 19 by omega),ite_eq_right (show j ≠ 20 by omega)]


theorem original_dual (record : Nonempty JointRecord) : L29Shape.DualStatement := by
  obtain ⟨r⟩ := record
  exact fun i _ _ _ h hp hv _ hn hm => cert_dual r i h hp hv hn hm

#print axioms cert_dual
#print axioms original_dual
end L18Finite
