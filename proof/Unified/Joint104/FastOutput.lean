import Unified.Joint104.Repacked
import Unified.Joint104.PeakWitness

namespace Joint104.Literal.ControlPack
open Control Lanes

def blockConfig (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (n m : Nat) : Nonzero.Config :=
  ⟨Cardinal.encoded Cardinal.ys22, Cardinal.width Cardinal.ys22, Cardinal.magnitude Cardinal.ys22,
    parameterChargeAt d raw basis globalSize n m, maximum (converted d raw basis n)⟩

theorem usePeak {raw m} (w : maximum raw = m) (d a n) :
    proposal d raw a n = blockConfig d raw a n m := by
  unfold proposal blockConfig
  rw [parameterCharge_eq w]

def plainCheck (b : Box) (r : Local.Input) (l : Leaf) (d : Control.Data)
    (raw : List (List Nat)) (basis : List Nat) (i m : Nat) :=
  let n := b.nx*b.nb
  let vs := candidate d raw basis n i
  let cfg := blockConfig d raw basis n m
  Nonzero.header cfg r b l &&
    (vs.length == n && vs.zipIdx.all (fun p => Nonzero.quick cfg r b l (0+p.2) p.1))

def pairCheck (b : Box) (r : Local.Input) (l u : Leaf) (d : Control.Data)
    (raw : List (List Nat)) (basis : List Nat) (i p m : Nat) :=
  let n := b.nx*b.nb
  Parameter.checkSplit b p r l u (blockConfig d raw basis n m) (candidate d raw basis n i)

theorem directCheck {b : Box} {d : Control.Data} {r l raw basis i m}
    (w : maximum raw = m) (len : d.param.low.length = b.nx*b.nb)
    (q : plainCheck b r l d raw basis i m = true) :
    testLeaf b r l d raw basis i = true := by
  simpa only [testLeaf, candidateGrid len, Bool.true_and, usePeak w, plainCheck] using q

theorem splitCheck {b : Box} {d : Control.Data} {r l u raw basis i p m}
    (w : maximum raw = m) (len : d.param.low.length = b.nx*b.nb)
    (q : pairCheck b r l u d raw basis i p m = true) :
    Control.testPair b r l u d raw basis i p = true := by
  simpa only [Control.testPair, candidateGrid len, Bool.true_and, usePeak w, pairCheck] using q

#print axioms directCheck
#print axioms splitCheck
end Joint104.Literal.ControlPack
