import Unified.Joint104.PanelProof

namespace Joint104.Control
open Literal Literal.Lanes Literal.ControlPack

def checkProducts (d : Data) (raw : List (List Nat)) (basis : List Nat) (n : Nat) :=
  (lower d.p).all (fun w => accepts cap w basis) &&
  (List.range n).all (siteTest d raw basis) &&
  d.param.low.all (ControlPack.checked cap (stacked d raw basis n))

theorem checkedProducts {d raw basis n start}
    (table : Input start raw) (amp : sourceBasis start basis)
    (h : checkProducts d raw basis n = true) : Products start d raw basis n := by
  simp only [checkProducts,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact ⟨table,amp,List.all_eq_true.mpr h.1.1,h.1.2,h.2⟩

def testPair (b : Box) (r : Local.Input) (l u : Leaf) (d : Data)
    (raw : List (List Nat)) (basis : List Nat) (i p : Nat) :=
  let n := b.nx*b.nb
  let vs := candidate d raw basis n i
  let cfg := proposal d raw basis n
  sameGrid d raw basis n i vs && Literal.Parameter.checkSplit b p r l u cfg vs

theorem single {b : Box} {ls : List Leaf} {l : Leaf} {p r d start i raw basis}
    (offset : start % 5 = 0) (hi : i < 5) (hp : p = start+i+1)
    (prod : Products start d raw basis (b.nx*b.nb))
    (plain : Joint104.Parameter.bisectBeta b.id p = false)
    (loc : ls[prefixLength b.id p]? = some l) (tag : l.panel = p)
    (h : testLeaf b r l d raw basis i = true) : PositivePanel b r d ls p := by
  obtain ⟨same,dom⟩ := leaf_ok h
  exact directPanel offset hi hp prod same (proposal_ok _ _ _ _).2 plain loc tag dom

theorem paired {b : Box} {ls : List Leaf} {l u : Leaf} {p r d start i raw basis}
    (offset : start % 5 = 0) (hi : i < 5) (hp : p = start+i+1)
    (prod : Products start d raw basis (b.nx*b.nb))
    (split : Joint104.Parameter.bisectBeta b.id p = true)
    (low : ls[prefixLength b.id p]? = some l) (high : ls[prefixLength b.id p+1]? = some u)
    (h : testPair b r l u d raw basis i p = true) : PositivePanel b r d ls p := by
  dsimp only [testPair] at h
  rw [Bool.and_eq_true] at h
  obtain ⟨same,checks⟩ := h
  exact splitPanel offset hi hp prod same (proposal_ok _ _ _ _).2
    (proposal_ok _ _ _ _).1 split low high (Literal.Parameter.splitFromRows checks)

#print axioms checkedProducts
#print axioms single
#print axioms paired
end Joint104.Control
