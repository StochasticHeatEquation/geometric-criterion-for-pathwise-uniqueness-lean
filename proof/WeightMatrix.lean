import WeightExp
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOps CertRoot SHEUnified.R1
noncomputable section
namespace CertDown
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {x β s w : ℝ}
def dArg (inner : Bool) (d : Encl x) (t : Encl s) (hd : 0 < d.val.lo) :
    Encl (1-Real.exp (s*(-1/x))) :=
  ⟨_,sub_mem one_mem (wideI_mem inner (mul_mem t.mem (divide_mem (neg_mem one_mem) d.mem hd)))⟩

def dKernel (inner outer : Bool) (a : Encl x) (b : Encl β) (t : Encl s)
    (hd : 0 < (scale a b).val.lo) (hp : 0 < (dArg inner (scale a b) t hd).val.lo) :
    Encl (kernel0 x β s) :=
  ⟨_,sub_mem (wideI_mem outer (mul_mem (sub_mem (add_mem (scale a b).mem b.mem) one_mem)
    (CertDown.logI_mem (dArg inner (scale a b) t hd).mem hp))) one_mem⟩


def dWeight (inner outer : Bool) (a : Encl x) (b : Encl β) (t : Encl s) (u : Encl w)
    (hd : 0 < (scale a b).val.lo) (hp : 0 < (dArg inner (scale a b) t hd).val.lo) :
    Encl (w*kernel0 x β s) :=
  ⟨_,mul_mem u.mem (dKernel inner outer a b t hd hp).mem⟩


structure DEntry (g : Rule19) (x β v : ℝ) where
  N : Nodes g
  a : Encl x
  b : Encl β
  u : Encl v
  inner : Bool
  outer : Bool
  pos : 0 < (scale a b).val.lo
  hs : ∀ p, 0 < (dArg inner (scale a b) (N.S p) pos).val.lo
  ht : ∀ p, 0 < (dArg inner (scale a b) (N.T p) pos).val.lo
  hj : ∀ p, 0 < (den u (N.J p)).val.lo
  hc : ∀ j, 0 < (factors shiftedPanel (N.p j) N.p j).val.lo ∨
    (factors shiftedPanel (N.p j) N.p j).val.hi < 0
  ws : List Unified.Local19.Grid
  cs : List Unified.Local19.Grid
  ls : List Unified.Local19.Grid
  fs : List Unified.Local19.Grid

namespace DEntry
variable {g : Rule19} {x β v : ℝ} (e : DEntry g x β v)
def W (p : SmallRow) : Encl (g.smallWeight x β p) :=
  dWeight e.inner e.outer e.a e.b (e.N.S p) (affWeight (e.N.small p.1) (e.N.w p.2)) e.pos (e.hs p)
def U (p : LastRow) : Encl (g.lastWeight x β p) :=
  dWeight e.inner e.outer e.a e.b (e.N.T p) (affWeight (e.N.width p.1) (e.N.w p.2)) e.pos (e.ht p)
def C (j : Fin shiftedPanel.n) (p : SmallRow) :
    Encl (shiftedPanel.cardinal (g.smallNode p) j) :=
  cardinal shiftedPanel (e.N.S p) e.N.p j (e.hc j)
def F (i : Fin 20) (p : JointRow) : Encl (shifted v i (g.jointNode p)) :=
  amplitude e.u (e.N.J p) i (e.hj p)

def raw (i : Fin 20) := asInput g x β v i e.W e.C e.U (e.F i) e.ws e.cs e.ls e.fs
theorem operands (i : Fin 20) : (e.raw i).Operands g x β v i :=
  assembled g x β v i e.W e.C e.U (e.F i) e.ws e.cs e.ls e.fs
end DEntry


variable (q : Brackets)
structure Checks (r : Fin 55) (k : Fin 22) (j : Fin 13) (l : Fin 19) where
  inner : Bool
  outer : Bool
  pos : 0 < (scale (endpts globalX j) (endpts globalBeta l)).val.lo
  hs : ∀ p, 0 < (dArg inner (scale (endpts globalX j) (endpts globalBeta l)) (q.nodes.S p) pos).val.lo
  ht : ∀ p, 0 < (dArg inner (scale (endpts globalX j) (endpts globalBeta l)) (q.nodes.T p) pos).val.lo
  hj : ∀ p, 0 < (den (endpts (positivePanel r) k) (q.nodes.J p)).val.lo
  hc : ∀ i, 0 < (factors shiftedPanel (q.nodes.p i) q.nodes.p i).val.lo ∨
    (factors shiftedPanel (q.nodes.p i) q.nodes.p i).val.hi < 0
  ws : List Unified.Local19.Grid
  cs : List Unified.Local19.Grid
  ls : List Unified.Local19.Grid
  fs : List Unified.Local19.Grid

def entry {r : Fin 55} {k : Fin 22} {j : Fin 13} {l : Fin 19} (t : Checks q r k j l) :
    DEntry q.L.rule (globalX.point j) (globalBeta.point l) (amplitudeNode r k) :=
  ⟨q.nodes,endpts globalX j,endpts globalBeta l,endpts (positivePanel r) k,
    t.inner,t.outer,t.pos,t.hs,t.ht,t.hj,t.hc,t.ws,t.cs,t.ls,t.fs⟩

def Test (D : TableArray ℤ) : Prop :=
  ∃ q : Brackets, ∀ r k j l i, ∃ t : Checks q r k j l,
    ((entry q t).raw i).Guard (D r k j l i)

theorem pass {D : TableArray ℤ} (h : Test D) : MatrixPass D := by
  obtain ⟨q,h⟩ := h
  apply CertMatrix.Raw.pass q.L
  intro r k j l i
  obtain ⟨t,ht⟩ := h r k j l i
  exact ⟨(entry q t).raw i,(entry q t).operands i,ht⟩

theorem table {D : TableArray ℤ} (h : Test D) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) {M x β : ℝ} (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55/10^12*M :=
  CertOrdinary.paper_table (pass h) r k c hc hx hb
#print axioms table
end CertDown
