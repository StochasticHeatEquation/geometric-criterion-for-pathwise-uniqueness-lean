import Primitive
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOps SHEUnified.R1 Set
noncomputable section
namespace CertRoot
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def rounded (t : ℝ) : Encl t :=
  ⟨⟨⌊t*S⌋,⌈t*S⌉⟩, scaled.mpr ⟨Int.floor_le _,Int.le_ceil _⟩⟩

def endpts (X : Panel) := panel X (rounded X.lo) (rounded X.hi)

def lo (u : Interval) : ℝ := (u.lo:ℝ)/2^224
def hi (u : Interval) : ℝ := (u.hi:ℝ)/2^224
structure Brackets where
  u : Fin 19 → Interval
  valid : ∀ i, (u i).lo = 0 ∧ (u i).hi = 0 ∨
    -1 < lo (u i) ∧ hi (u i) < 1 ∧ lo (u i) ≤ hi (u i) ∧
      (rodrigues 19).eval (lo (u i)) * (rodrigues 19).eval (hi (u i)) < 0
  disjoint : ∀ i j, i ≠ j → hi (u i) < lo (u j) ∨ hi (u j) < lo (u i)
  positive : ∀ i, 0 < (wd (u i)).lo

theorem zero_root : (rodrigues 19).eval 0 = 0 := by
  have h (n : ℕ) : (rodrigues (2*n+1)).eval 0 = 0 := by
    induction n with
    | zero => norm_num [rodrigues,Polynomial.derivative_sub,Polynomial.derivative_pow]
    | succ n ih =>
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,rec_eval,ih]
      ring
  exact h 9

namespace Brackets
variable (q : Brackets)

theorem exists_root (i : Fin 19) :
    ∃ t : ℝ, inside (q.u i) t ∧ (rodrigues 19).eval t = 0 ∧ t ∈ Ioo (-1:ℝ) 1 := by
  rcases q.valid i with h|⟨a,b,c,d⟩
  · exact ⟨0,by simp [inside,h.1,h.2],zero_root,by norm_num⟩
  · exact bracket a b c d

def t (i : Fin 19) := Classical.choose (q.exists_root i)
theorem spec (i : Fin 19) :
    inside (q.u i) (q.t i) ∧ (rodrigues 19).eval (q.t i) = 0 ∧ q.t i ∈ Ioo (-1:ℝ) 1 :=
  Classical.choose_spec (q.exists_root i)

theorem distinct : Function.Injective q.t := by
  intro i j h
  by_contra hn
  have a : q.t i ∈ Icc (lo (q.u i)) (hi (q.u i)) := (q.spec i).1
  have b : q.t j ∈ Icc (lo (q.u j)) (hi (q.u j)) := (q.spec j).1
  rcases q.disjoint i j hn with l|r
  · exact (a.2.trans_lt (l.trans_le b.1)).ne h
  · exact (b.2.trans_lt (r.trans_le a.1)).ne h.symm

def L : Legendre19 := orderedRule q.t q.distinct (fun i => (q.spec i).2.1) (fun i => (q.spec i).2.2)

def nodes : Nodes q.L.rule where
  t i := ⟨q.u i,(q.spec i).1⟩
  w i := ⟨weight (q.u i),weight_mem (q.spec i).1 (q.positive i)⟩
  small i := rounded (smallLeft i)
  last i := rounded (Rule19.lastLeft i)
  width i := rounded (Rule19.lastWidth i)
  p := endpts shiftedPanel

structure Checks (r : Fin 55) (k : Fin 22) (j : Fin 13) (l : Fin 19) where
  pos : 0 < (scale (endpts globalX j) (endpts globalBeta l)).val.lo
  hs : ∀ p, 0 < (arg (scale (endpts globalX j) (endpts globalBeta l)) (q.nodes.S p) pos).val.lo
  ht : ∀ p, 0 < (arg (scale (endpts globalX j) (endpts globalBeta l)) (q.nodes.T p) pos).val.lo
  hj : ∀ p, 0 < (den (endpts (positivePanel r) k) (q.nodes.J p)).val.lo
  hc : ∀ i, 0 < (factors shiftedPanel (q.nodes.p i) q.nodes.p i).val.lo ∨
    (factors shiftedPanel (q.nodes.p i) q.nodes.p i).val.hi < 0
  ws : List Unified.Local19.Grid
  cs : List Unified.Local19.Grid
  ls : List Unified.Local19.Grid
  fs : List Unified.Local19.Grid

def entry {r : Fin 55} {k : Fin 22} {j : Fin 13} {l : Fin 19} (t : q.Checks r k j l) :
    Entry q.L.rule (globalX.point j) (globalBeta.point l) (amplitudeNode r k) :=
  ⟨q.nodes,endpts globalX j,endpts globalBeta l,endpts (positivePanel r) k,
    t.pos,t.hs,t.ht,t.hj,t.hc,t.ws,t.cs,t.ls,t.fs⟩
end Brackets

def Test (D : TableArray ℤ) : Prop :=
  ∃ q : Brackets, ∀ r k j l i, ∃ t : q.Checks r k j l,
    ((q.entry t).raw i).Guard (D r k j l i)

theorem pass {D : TableArray ℤ} (h : Test D) : MatrixPass D := by
  obtain ⟨q,h⟩ := h
  apply CertOps.test_pass
  refine ⟨q.L,?_⟩
  intro r k j l i
  obtain ⟨t,ht⟩ := h r k j l i
  exact ⟨q.entry t,ht⟩

theorem table {D : TableArray ℤ} (h : Test D) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) {M x β : ℝ} (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55/10^12*M :=
  CertOrdinary.paper_table (pass h) r k c hc hx hb
#print axioms table
end CertRoot
