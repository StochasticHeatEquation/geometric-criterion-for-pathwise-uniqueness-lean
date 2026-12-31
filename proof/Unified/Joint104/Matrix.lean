import Unified.Theory01.Directory

/-! Read the full interval dictionary from exactly the prefix used in
Usage.directory.  No supplied list of matrices, ids or scales is needed. -/
namespace Joint104
open Theory01 Theory01.Usage

structure Band where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  rows : List Row

def readRow : List Nat → Option (Row × List Nat)
  | n :: xs => do
    let (ps,ys) ← readPairs n xs
    let v ← sparse (ps.flatMap fun p => [p.1,p.2]) [] (Vector.replicate 19 0)
    return (v,ys)
  | _ => none

def readBand : List Nat → Option (Band × List Nat)
  | a::b::c::d::n::xs => do
    let (rs,ys) ← many readRow n xs
    return (⟨a,b,c,d,rs⟩,ys)
  | _ => none

/-- s = a/b.  The pair (0,0) is reserved for the infinite right end.
The full ray has no inequalities, even at its finite left end. -/
def Band.arity (m : Band) :=
  if m.d = 0 then (if m.a = 0 then 0 else 6) else 13

def Band.wellFormed (m : Band) : Prop :=
  0 < m.b ∧ ((m.d = 0 ∧ m.c = 0) ∨
    (0 < m.d ∧ m.a * m.d < m.c * m.b)) ∧ m.rows.length = m.arity

instance (m : Band) : Decidable m.wellFormed := by unfold Band.wellFormed; infer_instance

def unitAt (k i : Nat) : Int := if i = k then 1 else 0

/-- The two columns for V and rV in each of the six products, in paper
order. In the last pair the second column is r². -/
def productColumn (q k i : Nat) : Int :=
  match q with
  | 0 => unitAt k i
  | 1 => unitAt (6+k) i
  | 2 => unitAt k i - unitAt (6+k) i
  | 3 => unitAt (9+k) i
  | 4 => unitAt k i - unitAt (9+k) i
  | _ => unitAt (1+k) i

def Band.den (m : Band) (j : Nat) :=
  if j = 12 then m.b*m.d else if m.d = 0 ∨ j%2 = 0 then m.b else m.d

/-- Numerators of sV−rV, rV−tV and r²−(s+t)r+st respectively. -/
def Band.num (m : Band) (j i : Nat) : Int :=
  let q := if m.d = 0 then j else j/2
  if j = 12 then
    (m.b : Int)*m.d*unitAt 2 i - ((m.a : Int)*m.d + (m.c : Int)*m.b)*unitAt 1 i +
      (m.a : Int)*m.c*unitAt 0 i
  else if m.d = 0 ∨ j%2 = 0 then
    (m.a : Int)*productColumn q 0 i - (m.b : Int)*productColumn q 1 i
  else
    (m.d : Int)*productColumn q 1 i - (m.c : Int)*productColumn q 0 i

def Scaled (m : Band) (j : Nat) (v : Row) : Prop :=
  0 < m.den j ∧ ∃ scale : Int, 0 < scale ∧
    ∀ i : Fin 19, v[i] * (m.den j : Int) ≤ scale * m.num j i.val

def checkRow (m : Band) (j : Nat) (v : Row) : Bool :=
  decide (0 < m.den j) && [2199023255552,1099511627776].any fun scale : Int =>
    decide (0 < scale) && (List.finRange 19).all fun i =>
      decide (v[i] * (m.den j : Int) ≤ scale * m.num j i.val)

theorem checkRow_sound {m j v} (ok : checkRow m j v = true) : Scaled m j v := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.all_eq_true] at ok
  obtain ⟨hd,s,_,hs,h⟩ := ok
  exact ⟨hd,s,hs,fun i => h i (by simp)⟩

def Band.Valid (m : Band) :=
  m.wellFormed ∧ ∀ (j : Nat) v, m.rows[j]? = some v → Scaled m j v

def checkBand (m : Band) :=
  decide m.wellFormed && (List.range m.rows.length).all fun j =>
    match m.rows[j]? with
    | some v => checkRow m j v
    | none => false

theorem checkBand_sound {m : Band} (ok : checkBand m = true) : m.Valid := by
  simp only [checkBand,Bool.and_eq_true] at ok
  obtain ⟨wf,h⟩ := ok
  refine ⟨of_decide_eq_true wf,?_⟩
  intro j v e
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  have t := List.all_eq_true.mp h j (List.mem_range.mpr lt)
  exact checkRow_sound (by simpa only [e] using t)

def directoryTest (result : Option (List Band × List Nat)) : Bool :=
  match result with
  | some (ms,[]) => (ms.map (fun m => m.rows.length) == (List.range 67).map extra) &&
      ms.all checkBand
  | _ => false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 128000000 in
theorem checked : directoryTest (many readBand 67 matrices) = true := by decide +kernel

theorem extract {r} (h : directoryTest r = true) :
    ∃ ms, r = some (ms,[]) ∧
      ms.map (fun m => m.rows.length) = (List.range 67).map extra ∧
      ∀ m ∈ ms, Band.Valid m := by
  match r with
  | none | some (_, _::_) => contradiction
  | some (ms,[]) =>
    simp only [directoryTest,Bool.and_eq_true] at h
    obtain ⟨counts,all⟩ := h
    exact ⟨ms,rfl,eq_of_beq counts,fun m hm => checkBand_sound (List.all_eq_true.mp all m hm)⟩

theorem dictionary :
    ∃ ms, many readBand 67 matrices = some (ms,[]) ∧
      ms.map (fun m => m.rows.length) = (List.range 67).map extra ∧
      ∀ m ∈ ms, Band.Valid m := extract checked

#print axioms checked
#print axioms dictionary
end Joint104
