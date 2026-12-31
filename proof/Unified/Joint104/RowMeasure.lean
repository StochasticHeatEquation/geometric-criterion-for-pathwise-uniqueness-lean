import Unified.Joint104.PeakWitness
import Unified.Joint104.Repacked

namespace Joint104.Literal.ControlPack
open Control

private theorem groupMax [LE α] [Max α] [OfNat α 0]
    (le : ∀ a b c : α, max a b ≤ c ↔ a ≤ c ∧ b ≤ c)
    (refl : ∀ a : α, a ≤ a) (anti : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (xs : List (List β)) (f : β → α) :
    (xs.flatMap (fun r => r.map f)).foldl max 0 =
    (xs.map (fun r => (r.map f).foldl max 0)).foldl max 0 := by
  have bound (ys : List α) (a m : α) :
      ys.foldl max a ≤ m ↔ a ≤ m ∧ ∀ y ∈ ys, y ≤ m := by
    induction ys generalizing a with
    | nil => simp
    | cons x ys ih =>
      simp only [List.foldl_cons, ih, le, List.forall_mem_cons, and_assoc]
  suffices h : ∀ m, (xs.flatMap (fun r => r.map f)).foldl max 0 ≤ m ↔
      (xs.map (fun r => (r.map f).foldl max 0)).foldl max 0 ≤ m from
    anti ((h _).mpr (refl _)) ((h _).mp (refl _))
  intro m
  simp only [bound,List.forall_mem_flatMap,List.forall_mem_map]
  exact ⟨fun h => ⟨h.1,fun x hx => ⟨h.1,h.2 x hx⟩⟩,
    fun h => ⟨h.1,fun x hx => (h.2 x hx).2⟩⟩

def rowMeasure (xs : List (List Fixed.I)) : Control.Size :=
  ⟨(xs.map (fun r => (r.map (fun x => x.hi - x.lo)).foldl max (0:Int))).foldl max 0,
   (xs.map (fun r => (r.map (fun x => x.lo.natAbs)).foldl max 0)).foldl max 0⟩

theorem measure_eq (xs : List (List Fixed.I)) : measure xs = rowMeasure xs := by
  unfold Control.measure Cardinal.width Cardinal.magnitude rowMeasure
  rw [groupMax (fun _ _ _ => Int.max_le) Int.le_refl Int.le_antisymm xs,
    groupMax (fun _ _ _ => Nat.max_le) Nat.le_refl Nat.le_antisymm xs]

def rowChargeAt (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (whole : Control.Size) (count m : Nat) :=
  let cs := List.range count
  let t := charge 247 ⟨0, m⟩ (rowMeasure d.weights)
  let r := charge 20 ⟨t, maximum (cs.map (projected d raw))⟩ (measure d.h)
  let e := charge 20 whole (measure d.p) + r
  charge count ⟨d.param.e, d.param.ma.toNat⟩ (fieldSize d raw basis e cs)

theorem reduceRows (d raw basis whole count m) :
    parameterChargeAt d raw basis whole count m = rowChargeAt d raw basis whole count m := by
  unfold parameterChargeAt rowChargeAt
  rw [measure_eq d.weights]

theorem linkedCandidate {d : Control.Data} {n : Nat} {raw basis i rows}
    (size : d.param.low.length = n) (eq : (candidate d raw basis n i == rows) = true) :
    sameGrid d raw basis n i rows = true := by
  rw [← beq_iff_eq.mp eq]
  exact candidateGrid size raw basis i

#print axioms reduceRows
#print axioms linkedCandidate
end Joint104.Literal.ControlPack
