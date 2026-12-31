import Tier8
import Amplitude4

noncomputable section
namespace L29Dual
open Unified.Theory06 Unified.Theory07 SHEUnified.Group24
open L29Rows (IntegerRow)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev IRow := ℕ → ℤ
def cast (z : IRow) : Row := fun i => (z i:ℝ)
def drift (drop : Bool) (r : IRow) : IRow := fun i =>
  if i = 5 ∧ drop = true then 0 else if slot i < 13 then r (slot i) else 0

-- Each occurrence has its own index and positive weight. Repeated indices count repeatedly.
structure Pairs (xs : List IntegerRow) where
  k : ℕ
  idx : Fin k → Fin xs.length
  w : Fin k → ℕ
  pos : ∀ j, 0 < w j

def residualI {xs : List IntegerRow} (r : IRow) (p : Pairs xs) : IRow := fun i =>
  2^43*r i - ∑ j, (p.w j:ℤ)*extend (xs.get (p.idx j)) i

def event {base extra : List IntegerRow} {n : ℝ → ℝ} {β : ℝ} {r : IRow} {drop : Bool}
    {a b c d : ℕ} (hb : 0 < b) (hy : Bounds (R7Support.vec n β))
    (ok : Valid n β base) (hx : MatrixPass a b c d extra)
    (p : Pairs (base ++ extra)) (test : Packed.Affine a b c d (residualI (drift drop r) p)) :
    Event (expand drop (cast r)) (R7Support.vec n β) a b c d where
  k := p.k
  w := p.w
  M := fun j => realRow ((base ++ extra).get (p.idx j))
  valid := fun lo hi j => extend_valid hy ok hx hb lo hi (List.get_mem _ _)
  test := by
    have he : (fun i => (residualI (drift drop r) p i:ℝ)) =
        delta (expand drop (cast r)) p.w (fun j => realRow ((base ++ extra).get (p.idx j))) := by
      funext i
      simp [residualI,delta,drift,expand,cast,realRow]
      norm_num
    rw [← he]
    exact Packed.cast_affine test

-- Infinity is the denominator-zero endpoint. Every finite transition is strict.
inductive PassChain (base : List IntegerRow) (drop : Bool) (r : IRow) : ℕ → ℕ → Prop
  | stop : PassChain base drop r 0 0
  | step {u v a b c d : ℕ} (extra : List IntegerRow) (p : Pairs (base ++ extra))
      (hv : 0 < v) (hb : 0 < b) (eq : a*v = u*b)
      (ord : if d = 0 then c = 0 else a*d < c*b)
      (hx : MatrixPass a b c d extra) (test : Packed.Affine a b c d (residualI (drift drop r) p))
      (next : PassChain base drop r c d) : PassChain base drop r u v

variable {n : ℝ → ℝ} {β : ℝ} {base : List IntegerRow} {drop : Bool} {r : IRow}

theorem chain {u v : ℕ} (hy : Bounds (R7Support.vec n β)) (ok : Valid n β base)
    (h : PassChain base drop r u v) : Chain (expand drop (cast r)) (R7Support.vec n β) u v := by
  induction h with
  | stop => exact .stop _
  | step extra p hv hb eq ord hx test _ ih =>
    exact .step hv hb eq ord (event hb hy ok hx p test) ih

def Checked (base : List IntegerRow) (drop : Bool) (r : IRow) :=
  (∀ j ∈ [2,3,13,14], r j < 0) ∧ PassChain base drop r 0 1

theorem checked (hy : Bounds (R7Support.vec n β)) (ok : Valid n β base)
    (h : Checked base drop r) : Tested (R7Support.vec n β) drop (cast r) := by
  have neg (j : ℕ) (hj : j ∈ [2,3,13,14]) : cast r j < 0 := by
    unfold cast
    exact_mod_cast h.1 j hj
  exact ⟨⟨neg 2 (by decide),neg 3 (by decide),neg 13 (by decide),neg 14 (by decide)⟩,
    chain hy ok h.2⟩

def GroupPass (base : List IntegerRow) (m : ℕ) (A : Tensor) :=
  ∃ drop : Bool, (drop = true ↔ ∃ k ≤ m, ∃ i ≤ 1, ∃ j ≤ 1, 0 ≤ A k i j 4) ∧
    ∀ k ≤ m, ∀ i ≤ 1, ∀ j ≤ 1, Checked base drop (A k i j)

theorem group_ok {m : ℕ} {A : Tensor} (hy : Bounds (R7Support.vec n β)) (ok : Valid n β base)
    (h : GroupPass base m A) : Group (R7Support.vec n β) m A := by
  obtain ⟨drop,flag,h⟩ := h
  exact ⟨drop,flag,fun k hk i hi j hj => checked hy ok (h k hk i hi j hj)⟩

theorem leaf_units {A : Tensor} {t : CertTree.Tree} {x y u w : ℝ}
    (h : CertTree.AtLeaf t x y A u w) : UnitPt u ∧ UnitPt w := by
  induction h with
  | here A hx hy => exact ⟨hx,hy⟩
  | next _ _ _ _ _ _ _ ih => exact ih

open CertAmp CertOrdered

inductive Sub (base : List IntegerRow) : Tensor → List Token → Prop where
  | full {A} : GroupPass base 21 A → Sub base A (.full :: terminal (lines 21 A))
  | chord {A} : GroupPass base 1 (lifted A) → Sub base A (.chord :: terminal (lines 1 (lifted A)))
  | split {A l r} : Sub base (halfLo A) l → Sub base (halfHi A) r →
      Sub base A (.split :: (l ++ r))

inductive Tail (base : List IntegerRow) : Tensor → List Token → Prop where
  | maximum {A d} : (d = true ↔ 0 ≤ greatest A 4) →
      Checked base d (greatest A) →
      Tail base A (.maximum :: terminal [greatest A])
  | other {A a} : Sub base A a → Tail base A a

def Residual (base : List IntegerRow) : Branch Token → Prop
  | .panel p a => Tail base (CertStream.tensor p) a
  | .split _ l r => Residual base l ∧ Residual base r

theorem sub_ok {A tags} (hy : Bounds (R7Support.vec n β)) (ok : L29Dual.Valid n β base)
    (h : Sub base A tags) : Subtree (R7Support.vec n β) A tags := by
  induction h with
  | full g => exact .full (group_ok hy ok g)
  | chord g => exact .chord (group_ok hy ok g)
  | split _ _ l r => exact .split l r

theorem tails_ok {b : Branch Token} (hy : Bounds (R7Support.vec n β)) (ok : L29Dual.Valid n β base)
    (h : Residual base b) : tails (R7Support.vec n β) b := by
  induction b with
  | panel p a =>
    rw [Residual] at h
    rw [tails]
    cases h with
    | maximum flag g => exact .maximum flag (checked hy ok g)
    | other g => exact .other (sub_ok hy ok g)
  | split d l r il ir =>
    rw [Residual] at h
    exact ⟨il h.1,ir h.2⟩

#print axioms chain
#print axioms tails_ok
end L29Dual
