import Unified.Joint104.SplitFromRows
import Unified.Joint104.ParameterShape

namespace Joint104.Control
open Literal Literal.ControlPack Literal.Nonzero Literal.Parameter Literal.Lanes

def prefixLength (b p : Nat) :=
  ((List.range p).flatMap fun q =>
    if Joint104.Parameter.bisectBeta b q then [(b,q,0),(b,q,1)] else [(b,q,0)]).length

def Output (b : Box) (ls : List Leaf) (p j : Nat) (x : Scalar) : Prop :=
  let n := prefixLength b.id p
  if Joint104.Parameter.bisectBeta b.id p then
    ∃ l u, ls[n]? = some l ∧ ls[n+1]? = some u ∧
      Terminal b p 0 j (scalarChild b true false x) l ∧
      Terminal b p 1 j (scalarChild b true true x) u
  else
    ∃ l, ls[n]? = some l ∧ Terminal b p 0 j x l

def FinalValue (b : Box) (r : Local.Input) (cfg : Config) (rows : List (List Nat))
    (j : Nat) (x : Scalar) :=
  ∀ a < 22, ∀ i < b.nx, ∀ k < b.nb,
    ∃ v w, rows[i*b.nb+k]? = some v ∧ cfg.weights[a]? = some w ∧
      x a i k = finish cfg r j (Nonzero.total j v w)

/-- The same products and the same radii supply all coordinates of the panel,
including both subtrees when the beta interval was bisected. -/
def PositivePanel (b : Box) (r : Local.Input) (d : Data) (ls : List Leaf) (p : Nat) :=
  ∃ start i raw basis rows cfg,
    start % 5 = 0 ∧ i < 5 ∧ p = start+i+1 ∧
    Products start d raw basis (b.nx*b.nb) ∧
    sameGrid d raw basis (b.nx*b.nb) i rows = true ∧
    configCharges d raw basis (b.nx*b.nb) cfg ∧ Converts cfg ∧
    (∃ l, header cfg r b l = true) ∧
    ∀ j < 15, ∃ x, FinalValue b r cfg rows j x ∧ Output b ls p j x

def score (b : Box) (r : Local.Input) (cfg : Config) (rows : List (List Nat)) (j : Nat) :
    Scalar := fun a i k =>
  finish cfg r j (Nonzero.total j (rows[i*b.nb+k]?.getD []) (cfg.weights[a]?.getD []))

theorem directPanel {b : Box} {ls : List Leaf} {l : Leaf} {r d p start i raw basis rows cfg}
    (offset : start % 5 = 0) (hi : i < 5) (hp : p = start+i+1)
    (prod : Products start d raw basis (b.nx*b.nb))
    (same : sameGrid d raw basis (b.nx*b.nb) i rows = true)
    (charges : configCharges d raw basis (b.nx*b.nb) cfg)
    (plain : Joint104.Parameter.bisectBeta b.id p = false)
    (loc : ls[prefixLength b.id p]? = some l)
    (tag : l.panel = p)
    (check : Dominates b r l cfg rows) :
    PositivePanel b r d ls p := by
  refine ⟨start,i,raw,basis,rows,cfg,offset,hi,hp,prod,same,charges,check.1,⟨l,check.2.1⟩,?_⟩
  intro j hj
  have head := check.2.1
  simp only [header,Bool.and_eq_true,beq_iff_eq] at head
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,box⟩,ord⟩,len⟩,_⟩,_⟩ := head
  have point (a : Nat) (ha : a < 22) (x : Nat) (hx : x < b.nx) (y : Nat) (hy : y < b.nb) :
      (∃ v w, rows[x*b.nb+y]? = some v ∧ cfg.weights[a]? = some w ∧
        score b r cfg rows j a x y = finish cfg r j (Nonzero.total j v w)) ∧
      Cut.dominates (atLayer l.layers a) b (x*b.nb+y) j (score b r cfg rows j a x y) := by
    have lt : x*b.nb+y < b.nx*b.nb := by
      have g := Nat.mul_le_mul_right b.nb (show x+1 ≤ b.nx from hx)
      rw [Nat.succ_mul] at g
      omega
    obtain ⟨v,w,hv,hw,t⟩ := dominates check lt ha hj
    rw [←check.1.1] at hw
    simp only [score,hv,hw,Option.getD_some]
    exact ⟨⟨v,w,rfl,rfl,rfl⟩,t⟩
  refine ⟨score b r cfg rows j,fun a ha x hx y hy => (point a ha x hx y hy).1,?_⟩
  simp only [Output,plain,Bool.false_eq_true,if_false]
  exact ⟨l,loc,box,tag,ord,len,fun a ha x hx y hy => (point a ha x hx y hy).2⟩

theorem splitPanel {b : Box} {ls : List Leaf} {l : Leaf} {r d p start i raw basis rows cfg u xs}
    (offset : start % 5 = 0) (hi : i < 5) (hp : p = start+i+1)
    (prod : Products start d raw basis (b.nx*b.nb))
    (same : sameGrid d raw basis (b.nx*b.nb) i rows = true)
    (charges : configCharges d raw basis (b.nx*b.nb) cfg) (conv : Converts cfg)
    (split : Joint104.Parameter.bisectBeta b.id p = true)
    (low : ls[prefixLength b.id p]? = some l)
    (high : ls[prefixLength b.id p+1]? = some u)
    (check : Endpoints b p r l u cfg rows xs) :
    PositivePanel b r d ls p := by
  refine ⟨start,i,raw,basis,rows,cfg,offset,hi,hp,prod,same,charges,conv,⟨l,check.1⟩,?_⟩
  intro j hj
  refine ⟨project j (read b xs),fun _ ha _ hx _ hy => rootEntry check hj hx hy ha,?_⟩
  simp only [Output,split,if_true]
  exact ⟨l,u,low,high,check.2.2 j hj⟩

#print axioms directPanel
#print axioms splitPanel
end Joint104.Control
