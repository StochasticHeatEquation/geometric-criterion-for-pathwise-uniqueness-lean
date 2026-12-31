import Rules4
open SHEUnified.R1 Unified.Local19
section
open CertBoxes CertLiteral CertZero Unified.Theory06 Unified.Local19 SHEUnified.R1 Finset
namespace CertStream
set_option maxHeartbeats 410000
set_option maxRecDepth 8192
variable {X Y : Panel} {j : ℕ} {D : TableArray ℤ}
theorem actual_node_matrix19 (b : Box) (hj : j < 15) (p : Analytic X Y j)
    (test : MatrixPass D) (r : Fin 55) (k : Fin 22) (v x β : ℝ) :
    node b D r k j v x β =
    (actual p).read (family b) (matrixTable test) r x β k := by
  let q := matrixTable test
  have e : q.entries = D := rfl
  have h (c : Fin 20 → ℝ) : readColumns D r k c x β = q.read r k c x β := by
    rw [← e]; exact read_columns_eq q r k c x β
  unfold node
  rw [decompose _ _ hj]
  unfold BoxRow.read BoxRow.raw
  rw [Polynomial.eval_add,controlRow_eval,controlRow_eval]
  simp only [neg_mul,sum_neg_distrib]
  rw [← sub_eq_add_neg,add_sub_right_comm]
  apply congrArg₂ (· + ·)
  · rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi := i.isLt
    simp only [actual,family,readF,ite_eq_left hi,B,d,dite_eq_left hi,Fin.eta,
      controlPoly_eval,h,mul_sub]
    try rfl
  · apply sum_congr rfl
    intro i _
    have hi : ¬ 9+i.val < 9 := by omega
    have ht : 9+i.val < 17 := by omega
    simp only [actual,family,readF,ite_eq_right hi,B,dite_eq_right hi,dite_eq_left ht,
      controlPoly_eval,value_curve]
    congr 3
    exact Fin.ext (by simp)

theorem envelope_actual_matrix19 (b : Box) (hj : j < 15) (p : Analytic X Y j)
    (test : MatrixPass D) (r : Fin 55) {v x β : ℝ}
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval) :
    |row b j v x β - fit2 X Y (fun i l => (positivePanel r).fit
      (fun k => node b D r k j (amplitudeNode r k) (X.point i) (Y.point l)) v) x β| ≤
      envelope X Y (M b) tableTolerance := by
  rw [actual_row b hj p (BoxRow.panel_mem r hv) hx hb]
  have he : (fun (i : Fin X.n) (l : Fin Y.n) => (positivePanel r).fit
      (fun k => node b D r k j (amplitudeNode r k) (X.point i) (Y.point l)) v) =
      (fun i l => (positivePanel r).fit
      ((actual p).read (family b) (matrixTable test) r (X.point i) (Y.point l)) v) := by
    funext i l
    apply congrArg (fun f => (positivePanel r).fit f v)
    funext k
    exact actual_node_matrix19 b hj p test r k (amplitudeNode r k) (X.point i) (Y.point l)
  rw [he]
  exact CertOrdinary.matrix_envelope (actual p) (family b) test r hx hb hv
end CertStream
end
section
open CertConversion CertTree Unified.Theory06 Unified.Local19 SHEUnified.R1
open CertBoxes CertLiteral
namespace CertStream
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {α : Type} {ok : TailTest α} {s : List (Event α)}
variable {X Y : Panel} {t : Tree} {A : Tensor} {T : Net}
variable {x β u w v : ℝ} {j : ℕ} {D : TableArray ℤ}
theorem positive_matrix19 (n : ℕ) (_hn : n < 35) (hj : j < 15) (p : Discs X Y j)
    (test : MatrixPass D) (r : Fin 55)
    (hx : x ∈ X.interval) (hb : β ∈ Y.interval) (hv : v ∈ (positivePanel r).interval)
    (hX : 0 < X.n-1) (hY : 0 < Y.n-1)
    (leaf : AtLeaf t (localPt X x) (localPt Y β) A u w)
    (read : Read ok (X.n-1) (Y.n-1) T s t)
    (hs : Rounded X Y (M (box n)) 0 j T
      (convert3 (positivePanel r) X Y (samples (box n) D j r X Y))) :
    row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 := by
  let W := convert3 (positivePanel r) X Y (samples (box n) D j r X Y)
  refine guarded_leaf hX hY hj (unit_mem hv) (unit_mem hx) (unit_mem hb) leaf (sound read)
    X Y _ 0 W W ?_ (fun _ _ _ _ _ _ => le_rfl) (upper hs).ok
  unfold W
  erw [convert3_eval (positivePanel r) X Y (samples (box n) D j r X Y) v x β rfl,zero_add]
  exact envelope_actual_matrix19 (box n) hj (resolved hj p) test r hx hb hv
end CertStream
end
section
open CertStream CertBoxes CertLiteral Unified.Local19 SHEUnified.R1 Set
namespace CertDisc
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {i : ℕ} (hi : i < 35) (p : LocalBox (box i))
include hi in
theorem full_positive_matrix19 {D : TableArray ℤ} (hD : MatrixPass D)
    (j : ℕ) (hj : j < 15) (r : Fin 55) {v x β : ℝ}
    (h : CertSign.InBox (box i) x β) (hv : v ∈ (positivePanel r).interval) :
    |CertStream.row (box i) j v x β - fit2 p.U p.V (fun k l => (positivePanel r).fit
      (samples (box i) D j r p.U p.V k l) v) x β| ≤
      envelope p.U p.V (M (box i)) tableTolerance :=
  envelope_actual_matrix19 _ hj (resolved hj (close hi p j hj)) hD r ((mem p).mpr h).1 ((mem p).mpr h).2 hv
end CertDisc
end
section
open CertStream CertTree Unified.Theory06 CertConversion CertBoxes CertDisc CertLiteral Unified.Local19
namespace CertOrdered
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {α : Type}
variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n)) {T : Net} (b : Branch α)
variable {v x β u w : ℝ} {A : Tensor}
include hn in
theorem positive_matrix19 {D : TableArray ℤ} (test : MatrixPass D)
    (r : Fin 55) (h : CertSign.InBox (box n) x β) (hv : v ∈ (positivePanel r).interval)
    (leaf : AtLeaf (tree b) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) T b)
    (hs : ∀ j < 15, Rounded p.U p.V (M (box n)) 0 j T
      (convert3 (positivePanel r) p.U p.V (samples (box n) D j r p.U p.V))) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 :=
  fun j hj => CertStream.positive_matrix19 n hn hj (close hn p j hj) test r
    ((CertDisc.mem p).mpr h).1 ((CertDisc.mem p).mpr h).2 hv (index p).1 (index p).2 leaf
    (read ok) (hs j hj)
end CertOrdered
end
section
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree CertDisc CertOrdered
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n))
variable {α : Type} (t : Branch α) (s : Source (box n) p.U p.V D)
variable {v x β u w : ℝ} {A : Tensor}
include hn in
theorem pos_pass_matrix19 (test : MatrixPass D)
    (g : Fin 11) (r : Fin 5) (h : CertSign.InBox (box n) x β)
    (hv : v ∈ (positivePanel (addr5 g r)).interval)
    (leaf : AtLeaf (tree t) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) (root s g r) t) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel (addr5 g r)) v) u w j / 2^38 :=
  CertOrdered.positive_matrix19 hn p t test (addr5 g r) h hv leaf ok
    (build_ok p.U p.V (M (box n)) (fun _ => 0) (fp (box n) D p.U p.V (addr5 g r))
      (atPositive s g r))
end CertBatch
end
section
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree CertDisc CertOrdered CertBatch
namespace CertPaper
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n))
variable {D : TableArray ℤ} {α : Type}
include hn in
theorem envelope_both_matrix19 (hD : MatrixPass D) (j : ℕ) (hj : j < 15) {x β : ℝ}
    (h : CertSign.InBox (box n) x β) :
    (∀ r : Fin 55, ∀ v ∈ (positivePanel r).interval,
      |CertStream.row (box n) j v x β - fit2 p.U p.V (fun k l => (positivePanel r).fit
        (samples (box n) D j r p.U p.V k l) v) x β| ≤
        envelope p.U p.V (M (box n)) tableTolerance) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 1/2^30 →
      |CertStream.row (box n) j v x β - fit2 p.U p.V
        (fun k l => CertStream.row (box n) j 0 (p.U.point k) (p.V.point l)) x β| ≤
        allowance (box n) j + envelope p.U p.V (M (box n)) tableTolerance) := by
  exact ⟨fun r _ hv => full_positive_matrix19 hn p hD j hj r h hv,
    fun _ hv hu => full_zero hn p j hj h hv hu⟩
include hn in
theorem controls_matrix19 (hD : MatrixPass D) (trees : Panels → Branch α) (hc : ControlTest p D trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (q : Panels) {v : ℝ} (hv : v ∈ rangeV q) :
    (∃ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w) ∧
    ∀ A u w, AtLeaf (tree (trees q)) (localPt p.U x) (localPt p.V β) A u w →
      ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        poly A (unitV q v) u w j / 2^38 := by
  obtain ⟨m,e,f⟩ := hc
  refine ⟨CertOrdered.cover p (trees q) h,?_⟩
  intro A u w leaf
  cases q with
  | none => exact zero_pass hn p _ (fromMatrices m) h hv.1 hv.2 leaf e
  | some i =>
    obtain ⟨g,r,rfl⟩ := all55 i
    exact pos_pass_matrix19 hn p _ (fromMatrices m) hD g r h hv leaf (f g r)
end CertPaper
end
#check @CertMatrix.Raw.pass
#print axioms CertMatrix.Raw.pass
#check @CertOrdinary.paper_table
#print axioms CertOrdinary.paper_table
#check @CertPaper.envelope_both_matrix19
#print axioms CertPaper.envelope_both_matrix19
#check @CertPaper.controls_matrix19
#print axioms CertPaper.controls_matrix19
