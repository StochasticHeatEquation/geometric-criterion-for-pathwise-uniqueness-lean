import L18A20Pack
import Old104SemanticControls
import OldAngleRow
import Chain18

/- Ordinary-side draft. Old104SemanticControls and OldAngleRow are the ordinary
   helper files. No import in this module selects the frozen joint target. -/
noncomputable section
namespace L18Link19.Direct
open MeasureTheory Unified.Theory06 Unified.Theory07 Unified.Theory07.Grid
open Unified.Theory02 (evalRow)
open CertBoxes CertConversion CertLiteral CertOrdered CertPaper CertAmp CertTree
open SHEUnified.R1 SHEUnified.Group24 Unified.Local19
open L29Dual (P)
open L29Grid
open V19Row
set_option maxHeartbeats 3500000

/-- The second constructor uses the *real* endpoint theorem, independently
    of which arithmetic program supplied its proof. -/
inductive SoundColumn (q p : ℝ) : Unified.Theory02.Row → Prop where
  | basic {c : Unified.Theory02.Row} {F : Unified.Theory02.Row → ℝ}
      (rule : L29Rows.Rule q p F) (eval : ∀ y, evalRow c y = F y) :
      SoundColumn q p c
  | angular {c : Unified.Theory02.Row} (k : L29Grid.Key)
      (i j : Theory05.Table.Angle) (e f s : ℚ)
      (lo : q = index i.j) (hi : p = index j.j)
      (b : 0 ≤ k.bare.b) (b' : k.bare.b < 1)
      (w : -1 < (k.w:ℝ)) (l : 0 < k.bare.lam)
      (left : R7Shift.Endpoint k.a k.B k.l k.b k.w (index i.j) (N i) e)
      (right : R7Shift.Endpoint k.a k.B k.l k.b k.w (index j.j) (N j) f)
      (pos : 0 < (s:ℝ)) (limit : q = 0 → N i ≤ (s:ℝ))
      (eval : ∀ Y, evalRow c Y =
        (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
        (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
        max (R7Shift.charge s (N i) q) (R7Shift.charge s (N j) p)*Y 0) :
      SoundColumn q p c

theorem column_bound {n : ℝ → ℝ} {q p β : ℝ}
    (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    (hq : 0 ≤ q) (hl : q ≤ β) (hu : β ≤ p) (hp : p ≤ 1/2) (hp' : 0 < p)
    {c : Unified.Theory02.Row} (h : SoundColumn q p c) :
    evalRow c (actualY n β) ≤ 0 := by
  cases h with
  | basic rule ev => rw [ev]; exact L29Rows.valid hn hm hq hl hu hp hp' rule
  | angular k i j e f s lo hi b b' w l left right pos lim ev =>
    rw [ev,lo,hi]
    rw [lo] at hq hl lim
    rw [hi] at hu hp hp'
    exact L29Rows.OldAngleSemantic.row_of_endpoints hn hm hq hl hu hp hp'
      b b' w l left right pos lim

/-- A single floor scale for the entire row. It is enough to enclose the
    actual column from below. No equality of interval evaluation algorithms. -/
theorem floor_bound {i : Fin 35} {n : ℝ → ℝ} {β : ℝ}
    (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    (hl : L29Rows.bottom i ≤ β) (hu : β ≤ L29Rows.top i)
    {r : L29Rows.IntegerRow} {f : ℕ → ℤ} {e : ℕ} {c : Unified.Theory02.Row}
    (h : SoundColumn (L29Rows.bottom i) (L29Rows.top i) c)
    (bound : ∀ j : Fin 19, (f j.val:ℝ) / 2^224 ≤ c j)
    (floor : ∀ j : Fin 19, r j * 2^224 ≤ f j.val * 2^e) :
    evalRow (L29Rows.castRow r) (actualY n β) ≤ 0 := by
  obtain ⟨hq,hqp,hp⟩ := L29Rows.box_bounds i.isLt
  let lo : Unified.Theory02.Row := fun j => (f j.val:ℝ)/2^224
  have ok := Old104Semantic.scaled_to_accepted r lo (2^224) (2^e)
    (fun j => f j.val) (by positivity) (by positivity)
    (fun j => by simp only [lo, Nat.cast_pow, Nat.cast_ofNat])
    (fun j => by simpa [mul_comm] using floor j)
  exact Unified.Theory02.transfer ok bound
    (actualY_nonneg hn hm (hq.trans hl) (hu.trans hp))
    (column_bound hn hm hq hl hu hp (hq.trans_lt hqp) h)

theorem oldPoint {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (hm : MatrixPass D) {trees : Panels → Branch Token}
    (test : Old104Semantic.ScalarRootTests q D trees)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (k : ℕ) (hk : k < 56) (t : ℝ) (ht : UnitPt t)
    (e : mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v) :
    atPoint (P (box i) x β v) t x β q.U.lo q.U.hi q.V.lo q.V.hi
      (tree (trees (panelOf k hk))) := by
  obtain ⟨hv,et⟩ := old_panel k hk ht e
  have major := (Old104Semantic.controls_scalar i.isLt q hm trees test h (panelOf k hk) hv).2
  intro u w hu hw ex eb A s z leaf j hj
  have ux := (unit_of_mix (q := q.U) hu ex).2
  have wb := (unit_of_mix (q := q.V) hw eb).2
  rw [ux,wb] at major
  have bound := major A s z leaf j hj
  rw [et] at bound
  rw [stored_label (box i) x β v j hj]
  exact bound

theorem oldTests {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (hm : MatrixPass D) {trees : Panels → Branch Token}
    (test : Old104Semantic.ScalarRootTests q D trees)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    {Y : Unified.Theory06.Row} (replay : packedPanels Y trees) :
    ∀ k < 56, ∀ t, UnitPt t →
      mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v →
      LocalTests Y (P (box i) x β v) t x β q.U.lo q.U.hi q.V.lo q.V.hi := by
  intro k hk t ht e
  exact legacy_tree (replay (panelOf k hk)) (oldPoint q hm test h k hk t ht e)

theorem pointwise {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (mat : MatrixPass D) {trees : Panels → Branch Token}
    (test : Old104Semantic.ScalarRootTests q D trees)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (hp : (2-β)*x+β ≤ 1) (hv : UnitPt v) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2))
    (replay : packedPanels (R7Support.vec n β) trees) :
    P (box i) x β v 19 < 0 ∧ P (box i) x β v 20 < 0 ∧
    (∑ j ∈ Finset.range 19, P (box i) x β v j * R7Support.vec n β j) ≤ -(1/2^28) := by
  have hd := CertSign.domain i i.isLt h
  obtain ⟨⟨lx,xh⟩,⟨ab,bb⟩⟩ := (CertDisc.mem q).mpr h
  exact Unified.Theory06.cert_dual (R7Support.bounds hn hm hd.2.1 hd.2.2)
    (density_rows n β).2.2 hv hd.1.1 hd.2.2 hp lx xh ab bb
    (fun clip => (physical_sign i h hv clip).2)
    (physical_fifth (box i) x β v) (missing_labels (box i) x β v)
    (oldTests q mat test h replay)

open Gen Gen.Par Gen.Par.Physical L18Finite
theorem downstream19 (dual : L29Shape.DualStatement) (P : Gen.Par) :
    L18Finite.Conclusion P := by
  obtain ⟨s,b,f,j,w,q,hj,ds,db,df,dj,dw,hq,hc,hm,hu,hp⟩ :=
    L18Finite.carry P (L18Finite.shape_by_dual dual P)
  rw [L18Finite.quotient_unique (suiteOf s j w b f hj) hq] at hc hm
  exact ⟨s,b,f,j,w,hj,ds,db,df,dj,dw,⟨hc,hm⟩,hu,hp⟩

#print axioms column_bound
#print axioms floor_bound
#print axioms oldPoint
#print axioms oldTests
#print axioms pointwise
#print axioms downstream19
end L18Link19.Direct
end
