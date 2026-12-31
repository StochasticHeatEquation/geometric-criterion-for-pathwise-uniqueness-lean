import OrdinaryTable
import OrdinaryArithmetic

noncomputable section
namespace CertMatrix
open Unified.Local19 SHEUnified.R1
open Unified.Theory07.Grid (Interval inside)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512

def grid (a : Interval) : Grid := ⟨a.lo,a.hi⟩

theorem grid_mem {a : Interval} {x : ℝ} (h : inside a x) : (grid a).contains x := by
  unfold inside at h
  unfold Grid.contains grid
  simp only
  rw [mul_comm]
  exact ⟨(div_le_iff₀ (by positivity : (0:ℝ) < 2^224)).mp h.1,
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^224)).mp h.2⟩

def largest (f : Grid → ℤ) : List Grid → ℤ
  | [] => 0
  | a::b => max (f a) (largest f b)

theorem le_largest (f : Grid → ℤ) {a : Grid} {s : List Grid} (h : a ∈ s) :
    f a ≤ largest f s := by
  induction s with
  | nil => simp at h
  | cons u s ih =>
    rw [largest]
    rcases List.mem_cons.mp h with rfl | hh
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

def width := largest (fun a => a.hi-a.lo)
def radius := largest (fun a => max |a.lo| |a.hi|)

theorem bounded {a : Grid} {s : List Grid} (h : a ∈ s) :
    a.limits (width s) (radius s) := by
  have hu := le_largest (fun b => max |b.lo| |b.hi|) h
  exact ⟨le_largest _ h,(le_max_left _ _).trans hu,(le_max_right _ _).trans hu⟩

def limits (s t : List Grid) : Limits := ⟨width s,width t,radius s,radius t⟩

structure Raw where
  W : SmallRow → Interval
  C : Fin shiftedPanel.n → SmallRow → Interval
  U : LastRow → Interval
  F : JointRow → Interval
  ws : List Grid
  cs : List Grid
  ls : List Grid
  fs : List Grid

namespace Raw
def first (q : Raw) (j : Fin shiftedPanel.n) :=
  outward (center (grid ∘ q.W) (grid ∘ q.C j)) ((limits q.ws q.cs).cost 1710)
def left (q : Raw) : JointRow → Grid := Sum.elim q.first (grid ∘ q.U)
def z (q : Raw) := center q.left (grid ∘ q.F)
def err (q : Raw) := (limits q.ls q.fs).cost 507

structure Guard (q : Raw) (D : ℤ) : Prop where
  w : ∀ p, grid (q.W p) ∈ q.ws
  c : ∀ j p, grid (q.C j p) ∈ q.cs
  l : ∀ p, q.left p ∈ q.ls
  f : ∀ p, grid (q.F p) ∈ q.fs
  size : |D| < 2^52
  cmp : |q.z-2^398*D|+q.err < 2^398

structure Operands (q : Raw) (g : Rule19) (x β v : ℝ) (i : Fin 20) : Prop where
  w : ∀ p, inside (q.W p) (g.smallWeight x β p)
  c : ∀ j p, inside (q.C j p) (shiftedPanel.cardinal (g.smallNode p) j)
  u : ∀ p, inside (q.U p) (g.lastWeight x β p)
  f : ∀ p, inside (q.F p) (shifted v i (g.jointNode p))

def inputs {q : Raw} {g : Rule19} {x β v : ℝ} {i : Fin 20} {D : ℤ}
    (h : q.Operands g x β v i) (ok : q.Guard D) : g.Inputs x β v i where
  W := grid ∘ q.W
  C j := grid ∘ q.C j
  U := grid ∘ q.U
  F := grid ∘ q.F
  pre := limits q.ws q.cs
  post := limits q.ls q.fs
  hW p := grid_mem (h.w p)
  hC j p := grid_mem (h.c j p)
  hU p := grid_mem (h.u p)
  hF p := grid_mem (h.f p)
  lW p := bounded (ok.w p)
  lC j p := bounded (ok.c j p)
  lU p := bounded (ok.l (.inr p))
  lF p := bounded (ok.f p)
  lFirst j := bounded (ok.l (.inl j))

theorem pass {D : TableArray ℤ} (L : Legendre19)
    (checks : ∀ r k j l i, ∃ q : Raw,
      q.Operands L.rule (globalX.point j) (globalBeta.point l) (amplitudeNode r k) i ∧
      q.Guard (D r k j l i)) : MatrixPass D := by
  refine ⟨L.t,L.distinct,L.root,L.interior,?_⟩
  intro r k j l i
  obtain ⟨q,h,ok⟩ := checks r k j l i
  exact ⟨inputs h ok,ok.cmp⟩

#print axioms grid_mem
#print axioms le_largest
#print axioms bounded
#print axioms inputs
#print axioms pass
end Raw
end CertMatrix

