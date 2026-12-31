import Cardinal
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open SHEUnified.R1
noncomputable section
namespace CertOps
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

structure Nodes (g : Rule19) where
  t : ∀ i, Encl (g.t i)
  w : ∀ i, Encl (g.w i)
  small : ∀ i, Encl (smallLeft i)
  last : ∀ i, Encl (Rule19.lastLeft i)
  width : ∀ i, Encl (Rule19.lastWidth i)
  p : ∀ j, Encl (shiftedPanel.point j)

namespace Nodes
variable {g : Rule19} (N : Nodes g)
def S (p : SmallRow) : Encl (g.smallNode p) :=
  affNode (N.small p.1) (N.small p.1) (N.t p.2)
def T (p : LastRow) : Encl (g.lastNode p) :=
  affNode (N.last p.1) (N.width p.1) (N.t p.2)
def J (p : JointRow) : Encl (g.jointNode p) := by
  cases p with
  | inl j => exact N.p j
  | inr p => exact N.T p
end Nodes

structure Entry (g : Rule19) (x β v : ℝ) where
  N : Nodes g
  a : Encl x
  b : Encl β
  u : Encl v
  pos : 0 < (scale a b).val.lo
  hs : ∀ p, 0 < (arg (scale a b) (N.S p) pos).val.lo
  ht : ∀ p, 0 < (arg (scale a b) (N.T p) pos).val.lo
  hj : ∀ p, 0 < (den u (N.J p)).val.lo
  hc : ∀ j, 0 < (factors shiftedPanel (N.p j) N.p j).val.lo ∨
    (factors shiftedPanel (N.p j) N.p j).val.hi < 0
  ws : List Unified.Local19.Grid
  cs : List Unified.Local19.Grid
  ls : List Unified.Local19.Grid
  fs : List Unified.Local19.Grid

namespace Entry
variable {g : Rule19} {x β v : ℝ} (e : Entry g x β v)
def W (p : SmallRow) : Encl (g.smallWeight x β p) :=
  weighted e.a e.b (e.N.S p) (affWeight (e.N.small p.1) (e.N.w p.2)) e.pos (e.hs p)
def U (p : LastRow) : Encl (g.lastWeight x β p) :=
  weighted e.a e.b (e.N.T p) (affWeight (e.N.width p.1) (e.N.w p.2)) e.pos (e.ht p)
def C (j : Fin shiftedPanel.n) (p : SmallRow) :
    Encl (shiftedPanel.cardinal (g.smallNode p) j) :=
  cardinal shiftedPanel (e.N.S p) e.N.p j (e.hc j)
def F (i : Fin 20) (p : JointRow) : Encl (shifted v i (g.jointNode p)) :=
  amplitude e.u (e.N.J p) i (e.hj p)

def raw (i : Fin 20) := asInput g x β v i e.W e.C e.U (e.F i) e.ws e.cs e.ls e.fs
theorem operands (i : Fin 20) : (e.raw i).Operands g x β v i :=
  assembled g x β v i e.W e.C e.U (e.F i) e.ws e.cs e.ls e.fs
end Entry

def Test (D : TableArray ℤ) : Prop :=
  ∃ L : Legendre19, ∀ r k j l i, ∃ e : Entry L.rule (globalX.point j) (globalBeta.point l)
    (amplitudeNode r k), (e.raw i).Guard (D r k j l i)

theorem test_pass {D : TableArray ℤ} (h : Test D) : MatrixPass D := by
  obtain ⟨L,hs⟩ := h
  apply CertMatrix.Raw.pass L
  intro r k j l i
  obtain ⟨e,he⟩ := hs r k j l i
  exact ⟨e.raw i,e.operands i,he⟩

theorem table {D : TableArray ℤ} (h : Test D) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) {M x β : ℝ} (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55/10^12*M :=
  CertOrdinary.paper_table (test_pass h) r k c hc hx hb

#print axioms Entry.operands
#print axioms test_pass
#print axioms table
end CertOps
