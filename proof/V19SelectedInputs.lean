import V19SelectedStrict
noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Unified.Local19 SHEUnified.R1
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512


open V19Table
open Joint104.Literal.Fixed (I meshPoints)
open Joint104.Literal.Cardinal (nodes)

def weight (p : I × I) (d : I × I × I) :=
  computeWeight Trans.lnTwo p d

def legal (p : I × I) (d : I × I × I) :=
  GoodArgs d (weight p d).1 (weight p d).2.1 (weight p d).2.2.1

theorem early_operand (a : Selection) (p : SmallRow) (j : Fin 247) :
    ∃ m d, meshPoints[small p]? = some m ∧ constants[j.val]? = some d ∧
      legal m d ∧ original.W (small p) j = project (weight m d).2.2.2 := by
  obtain ⟨m,c,d,hm,hc,hd,good,eq,_⟩ := pre_data a (small_lt p) j.isLt
  refine ⟨m,d,hm,hd,good,?_⟩
  change project (rightEntry j (picked reductionData (small p))) = _
  rw [picked,hc,Option.getD_some,eq]
  rfl

theorem late_operand (a : Selection) (p : LastRow) (j : Fin 247) :
    ∃ m d, meshPoints[1710+late p]? = some m ∧ constants[j.val]? = some d ∧
      legal m d ∧ original.U (late p) j = project (weight m d).2.2.2 := by
  have hl := late_lt p
  have e := a.parameters (32+late p) (by omega) _ j.isLt
  rw [RightOrigin,ite_eq_right (by omega : ¬32+late p < 32),
    Nat.add_sub_cancel_left] at e
  obtain ⟨m,d,hm,hd,good,eq⟩ := e
  exact ⟨m,d,hm,hd,good,congrArg project eq⟩

theorem cardinal_operand (a : Selection) (l : Fin 32) (p : SmallRow) :
    ∃ m, meshPoints[small p]? = some m ∧
      ((lagDen (nodes 32) l).hi < 0 ∨ 0 < (lagDen (nodes 32) l).lo) ∧
      original.C l (small p) = project (scalarCardinal (nodes 32) l m.1) := by
  obtain ⟨m,d,hm,_⟩ := early_operand a p 0
  obtain ⟨len,sg,values⟩ := lag_data a l.isLt
  refine ⟨m,hm,sg,?_⟩
  have t := congrArg (fun xs : List I => xs[small p]?) values
  have pos : small p < (lag l).length := by rw [len.1]; exact small_lt p
  change (((meshPoints.take 1710).map Prod.fst).map (scalarCardinal (nodes 32) l))[small p]? = ((lag l).map leftEntry)[small p]? at t
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_take_of_lt (small_lt p),
    hm,Option.map_some,Option.map_some,List.getElem?_map,List.getElem?_eq_getElem pos,
    Option.map_some] at t
  change project (leftEntry (picked (lag l) (small p))) = _
  rw [picked,List.getElem?_eq_getElem pos,Option.getD_some,← Option.some.inj t]

/-- Real interpretations only, at the actual old operands. Every lookup,
    sign/denominator guard and same-table equality is derived separately. -/
structure Interpret (L : Legendre19) : Prop where
  W : ∀ (x : Fin 13) (b : Fin 19) (p : SmallRow) m d,
    meshPoints[small p]? = some m → constants[x.val*19+b.val]? = some d →
    legal m d → (project (weight m d).2.2.2).contains
      (L.rule.smallWeight (globalX.point x) (globalBeta.point b) p)
  C : ∀ (l : Fin 32) (p : SmallRow) m,
    meshPoints[small p]? = some m →
    ((lagDen (nodes 32) l).hi < 0 ∨ 0 < (lagDen (nodes 32) l).lo) →
    (project (scalarCardinal (nodes 32) l m.1)).contains
      (shiftedPanel.cardinal (L.rule.smallNode p) l)
  U : ∀ (x : Fin 13) (b : Fin 19) (p : LastRow) m d,
    meshPoints[1710+late p]? = some m → constants[x.val*19+b.val]? = some d →
    legal m d → (project (weight m d).2.2.2).contains
      (L.rule.lastWeight (globalX.point x) (globalBeta.point b) p)
  H : ∀ (i : Fin 55) (v : Fin 22) (k : Fin 20) (p : JointRow) panel s,
    Product.panels[i.val]? = some panel → panel.slices[v.val*20+k.val]? = some s →
    Product.HFactor i v k (joint p) panel s →
    (project (Product.hInterval i v k (joint p))).contains
      (shifted (Unified.Local19.amplitudeNode i v) k (L.rule.jointNode p))

theorem sources {L : Legendre19} (a : Selection) (h : Interpret L) :
    original.Sources L := by
  refine ⟨C_bound a,W_bound a,?_,?_,?_,?_⟩
  · intro x b p
    obtain ⟨m,d,hm,hd,g,e⟩ := early_operand a p ⟨x.val*19+b.val,by omega⟩
    rw [e]
    exact h.W x b p m d hm hd g
  · intro l p
    obtain ⟨m,hm,hden,e⟩ := cardinal_operand a l p
    erw [e]
    exact h.C l p m hm hden
  · intro x b p
    obtain ⟨m,d,hm,hd,g,e⟩ := late_operand a p ⟨x.val*19+b.val,by omega⟩
    rw [e]
    exact h.U x b p m d hm hd g
  · intro i v k p
    obtain ⟨panel,s,hp,hs,t⟩ :=
      a.amplitudes _ i.isLt _ v.isLt _ k.isLt _ (joint_lt p)
    exact h.H i v k p panel s hp hs t

theorem matrix_of_selection {L : Legendre19} (a : Selection) (h : Interpret L) :
    MatrixPass table := Factors.matrix_pass (sources a h) (strict a)

theorem original_matrix {L : Legendre19} (h : Interpret L) : MatrixPass table :=
  matrix_of_selection selected h

#print axioms early_operand
#print axioms late_operand
#print axioms cardinal_operand
#print axioms sources
#print axioms original_matrix
end V19Receipt
