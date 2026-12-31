import Replay8

noncomputable section
namespace L29Dual
open Unified.Theory06 Unified.Theory07 Unified.Local19
open CertConversion CertBoxes CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure BoxData (D : TableArray ℤ) (i : Fin 35) where
  base : List L29Rows.IntegerRow
  support : ∀ r ∈ base, L29Rows.ExactRow (L29Rows.bottom i) (L29Rows.top i) r
  localBox : CertDisc.LocalBox (box i)
  trees : CertPaper.Panels → Branch Token
  controls : ControlTest localBox D trees
  residual : ∀ q, Residual base (trees q)

structure Record where
  table : TableArray ℤ
  tablePass : TableTest table
  data : ∀ i : Fin 35, BoxData table i

def F (b : Box) := CertZero.fields (CertStream.B b) (CertStream.d b)
def R (x β : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  f v - ∫ s in Set.Ioi (0:ℝ), paperKernel x β s * CertSign.shift (CertSign.D f) v s

theorem firstNine (b : Box) (k : Fin 9) (v x β : ℝ) :
    F b v x β k.val = R x β (Afun b k) v := by
  simp only [F,CertZero.fields,CertStream.B,CertStream.d,ite_eq_left k.isLt,dite_eq_left k.isLt]
  exact literal_R b k v x β

theorem lastEight (b : Box) (k : Fin 8) (v x β : ℝ) :
    F b v x β (9+k.val) = CertLiteral.eval (J19 b k) v := by
  have ha : ¬9+k.val < 9 := by omega
  have hb : 9+k.val < 17 := by omega
  simp only [F,CertZero.fields,CertStream.B,ite_eq_right ha,dite_eq_right ha,dite_eq_left hb]
  have he : (⟨9+k.val-9,by omega⟩ : Fin 8) = k := Fin.ext (by simp)
  rw [he,← CertZero.value_curve,bern]

def packed (b : Box) (x β v : ℝ) : Row := fun j => CertStream.row b j v x β
def P (b : Box) (x β v : ℝ) : Row := fun j =>
  if j = 19 then packed b x β v 13 else if j = 20 then packed b x β v 14
  else expand false (packed b x β v) j

theorem P5 (i : Fin 35) {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (hp : (2-β)*x+β ≤ 1) (hv : UnitPt v) : packed (box i) x β v 4 ≤ 0 := by
  have hf : F (box i) v x β 3 = R x β (CertSign.actualJ (box i)) v := by
    have he : Afun (box i) 3 = CertSign.actualJ (box i) := by
      change CertSign.poly (c (box i) 3) = CertSign.poly (CertSign.ctrl (box i))
      rw [cJ]
    rw [← he]
    exact firstNine (box i) 3 v x β
  have hj : 0 ≤ R x β (CertSign.actualJ (box i)) v :=
    ((CertSign.cert_sign i i.isLt).2.2 x β h hp v hv).2
  have hd := CertSign.domain i i.isLt h
  change -(2*((2-β)*x)*(119/100))*F (box i) v x β 3 ≤ 0
  rw [hf]
  have hd' : 0 ≤ 2-β := by linarith [hd.2.2]
  have hx : 0 ≤ x := by linarith [hd.1.1]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hj

theorem positive_cover (v : ℝ) (hv : UnitPt v) (h : 1/2^30 ≤ v) :
    ∃ r : Fin 55, v ∈ (positivePanel r).interval := by
  have aux (m : ℕ) (hu : v ≤ Unified.Local19.edge (m+1)) :
      ∃ k ≤ m, Unified.Local19.edge k ≤ v ∧ v ≤ Unified.Local19.edge (k+1) := by
    induction m with
    | zero => exact ⟨0,le_rfl,by rwa [edge_initial],hu⟩
    | succ m ih =>
      rcases le_total (Unified.Local19.edge (m+1)) v with hl|hl
      · exact ⟨_,le_rfl,hl,hu⟩
      obtain ⟨k,hk,l,u⟩ := ih hl
      exact ⟨k,by omega,l,u⟩
  obtain ⟨k,hk,hl,hu⟩ := aux 54 (by rw [show 54+1 = 55 from rfl,edge_final]; exact hv.2)
  exact ⟨⟨k,by omega⟩,hl,hu⟩


theorem choose_panel (v : ℝ) (hv : UnitPt v) :
    ∃ q : CertPaper.Panels, v ∈ rangeV q ∧ UnitPt (unitV q v) := by
  rcases le_total v (1/2^30) with h|h
  · exact ⟨none,⟨hv.1,h⟩,mul_nonneg hv.1 (by norm_num),by change v*2^30 ≤ 1; linarith⟩
  obtain ⟨q,hq⟩ := positive_cover v hv h
  exact ⟨some q,hq,unit_mem hq⟩

theorem checked_packet {D : TableArray ℤ} {i : Fin 35} (b : BoxData D i)
    (q : CertPaper.Panels) :
    ∃ T, CertOrdered.check (b.localBox.U.n-1) (b.localBox.V.n-1) T (b.trees q) := by
  obtain ⟨m,h0,hp⟩ := b.controls
  cases q with
  | none => exact ⟨_,h0⟩
  | some k =>
    obtain ⟨g,r,rfl⟩ := CertBatch.all55 k
    exact ⟨_,hp g r⟩

theorem cert_dual (r : Record) (i : Fin 35)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β) (hp : (2-β)*x+β ≤ 1)
    (hv : UnitPt v) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    P (box i) x β v 19 < 0 ∧ P (box i) x β v 20 < 0 ∧
    (∑ j ∈ range 19, P (box i) x β v j * R7Support.vec n β j) ≤ -(1/2^28) := by
  let b := r.data i
  obtain ⟨bounds,baseok⟩ := L29Rows.cert_support_exact i.isLt b.base b.support hn hm
    (β := β) (by unfold L29Rows.bottom; linarith [h.2.2.1])
    (by unfold L29Rows.top; linarith [h.2.2.2])
  obtain ⟨q,hq,ht⟩ := choose_panel v hv
  obtain ⟨⟨A,u,w,leaf⟩,major⟩ := CertPaper.controls i.isLt b.localBox r.tablePass b.trees
    b.controls h q hq
  obtain ⟨T,hcheck⟩ := checked_packet b q
  have cert := CertAmp.at_leaf hcheck (tails_ok bounds baseok (b.residual q)) leaf
  obtain ⟨hu,hw⟩ := leaf_units leaf
  have result := Unified.Theory06.dual cert bounds ht hu hw (P5 i h hp hv) (by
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

#check cert_dual
#print axioms cert_dual
end L29Dual