import Unified.Joint104.ControlLink

namespace Joint104.Literal.ControlPack
open Control
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

/-- Propose the unsigned words of 15 coefficients at a single amplitude.
Every projection is independently checked by sameGrid. -/
def repack (zs : List Nat) (a : Nat) :=
  zs.foldr (fun z tail => ((z >>> (512*a)) % 2^512) + (tail <<< 512)) 0

def candidate (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (count i : Nat) :=
  (converted d raw basis count).map fun zs =>
    (List.range 22).map fun h => repack zs (22*i+h)

def proposal (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (count : Nat) : Nonzero.Config :=
  ⟨Cardinal.encoded Cardinal.ys22, Cardinal.width Cardinal.ys22, Cardinal.magnitude Cardinal.ys22,
   parameterCharge d raw basis globalSize count,maximum (converted d raw basis count)⟩

theorem proposal_ok (d raw basis n) :
    Nonzero.Converts (proposal d raw basis n) ∧
    configCharges d raw basis n (proposal d raw basis n) := by
  exact ⟨Nonzero.converts (c := proposal d raw basis n) ⟨rfl,rfl,rfl⟩,rfl,rfl⟩

def testLeaf (b : Box) (r : Local.Input) (l : Lanes.Leaf) (d : Control.Data)
    (raw : List (List Nat)) (basis : List Nat) (i : Nat) :=
  let n := b.nx*b.nb
  let vs := candidate d raw basis n i
  let cfg := proposal d raw basis n
  sameGrid d raw basis n i vs && Nonzero.header cfg r b l &&
    (vs.length == n && vs.zipIdx.all (fun p => Nonzero.quick cfg r b l (0+p.2) p.1))

theorem leaf_ok {b r l d raw basis i} (h : testLeaf b r l d raw basis i = true) :
    let n := b.nx*b.nb
    let vs := candidate d raw basis n i
    let cfg := proposal d raw basis n
    sameGrid d raw basis n i vs = true ∧ Nonzero.Dominates b r l cfg vs := by
  simp only [testLeaf,Bool.and_eq_true] at h
  exact ⟨h.1.1,(proposal_ok _ _ _ _).1,h.1.2,Nonzero.fastChunk h.1.2 (by simpa only [Bool.and_eq_true] using h.2)⟩

#print axioms leaf_ok
end Joint104.Literal.ControlPack
