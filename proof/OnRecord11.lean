import Record11
import Tape10
open CertBoxes CertBatch CertTree CertStream CertOrdered CertPaper CertDisc CertConversion SHEUnified.R1 Unified.Local19 Unified.Theory06
noncomputable section
namespace Record11
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {S : Theory01.Field → Prop} (w : Theory01.Record S)

variable {b : Theory01.Box} {p : Theory01.Panel} {ok : Packet → List T → Prop}
theorem locate {n es t k} (h : Decode w b p ok n es t k)
    {x y u v : ℝ} {A : Tensor} (l : AtLeaf (tree t) x y A u v) :
    ∃ j, n ≤ j ∧ j < k ∧ ∃ (hj : S (.leaf (b,p,j))) (a before after : List T),
      A = tensor (w (.leaf (b,p,j)) hj) ∧ ok (w (.leaf (b,p,j)) hj) a ∧
      es = before ++ (.leaf j :: a) ++ after := by
  induction h generalizing x y u v with
  | leaf n hj tail shape pass =>
    cases l
    exact ⟨n,le_rfl,by omega,hj,tail,[],[],rfl,pass,by simp⟩
  | @split d i j k a c left right hl hr il ir =>
    cases l with
    | next _ side _ _ _ _ e =>
      cases side
      · obtain ⟨o,lo,hi,ho,z,u,v,ha,hp,rfl⟩ := il e
        exact ⟨o,lo,hi.trans (forward w hr),ho,z,.split (axis d) :: u,v ++ c,ha,hp,by simp⟩
      · obtain ⟨o,lo,hi,ho,z,u,v,ha,hp,rfl⟩ := ir e
        exact ⟨o,(forward w hl).le.trans lo,hi,ho,z,.split (axis d) :: (a ++ u),v,ha,hp,by simp⟩

variable {n : ℕ} (hn : n < 35) (q : LocalBox (box n))
    (all : ∀ t, S (.table t)) (ok : Packet → List T → Prop)
def tests (hn : n < 35) (q : LocalBox (box n)) (all : ∀ t, S (.table t))
    (ok : Packet → List T → Prop) (trees : Panels → Branch T) :=
  let a := fromMatrices (Guard10.actual q (table w all) hn)
  source w (validBox n hn) ok trees ∧
  Guard10.scan (q.U.n-1) (q.V.n-1) (events (trees none)) [root0 a] ∧
  ∀ g r, Guard10.scan (q.U.n-1) (q.V.n-1) (events (trees (some (addr5 g r)))) [root a g r]

theorem controls (trees : Panels → Branch T)
    (ht : TableTest (table w all)) (hc : tests w hn q all ok trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (s : Panels) {v : ℝ} (hv : v ∈ rangeV s) :
    (∃ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z) ∧
    ∀ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z →
      (∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        poly A (unitV s v) u z j / 2^38) ∧
      ∃ (hs : S (.stream (validBox n hn) (panel s))) (i : ℕ)
        (hi : S (.leaf (validBox n hn,panel s,i))) (a before after : List T),
        A = tensor (w (.leaf (validBox n hn,panel s,i)) hi) ∧
        ok (w (.leaf (validBox n hn,panel s,i)) hi) a ∧
        w (.stream (validBox n hn) (panel s)) hs = before ++ (.leaf i :: a) ++ after := by
  have pass := Guard10.control_of_scan hn q (table w all) trees hc.2.1 hc.2.2
  have full := CertPaper.controls hn q ht trees pass h s hv
  refine ⟨full.1,?_⟩
  intro A u z leaf
  obtain ⟨hs,k,e⟩ := hc.1 s
  obtain ⟨i,_,_,hi,a,b,c,eq,pay,stream⟩ := locate w e leaf
  exact ⟨full.2 A u z leaf,hs,i,hi,a,b,c,eq,pay,stream⟩
#check controls
#print axioms locate
#print axioms controls
end Record11
