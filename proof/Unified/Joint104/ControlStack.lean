import Unified.Joint104.ControlPack

-- Upstream/Stack
namespace Joint104.Literal.ControlPack
open Block Width
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

def applyRows (v : List Nat) (r : List (List Int)) := r.map (fun w => value w v)
def calculate (xs : List Int) (r : List (List Int)) := r.map (quantized xs)
def Limited (m : Nat) (xs : List Int) := ∀ x ∈ xs, x.natAbs ≤ m

theorem assemble {r : List (List Int)} {m : Nat} {f : List Int → Nat}
    {g : Nat → List Int → Int}
    (a : ∀ w ∈ r, Bound 231 (f w) ∧ ∀ i < 110, decode (f w) i = g i w ∧
      (decode (f w) i).natAbs ≤ m) :
    Ready (r.map f) ∧ ∀ i < 110, readRow i (r.map f) = r.map (g i) ∧
      Limited m (r.map (g i)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact (a w hw).1
  intro i hi
  constructor
  · rw [readRow,List.map_map]
    exact List.map_congr_left (fun w hw => ((a w hw).2 i hi).1)
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have e := (a w hw).2 i hi
    rw [←e.1]
    exact e.2

theorem exactRows {v r m} (a : Ready v)
    (h : List.all r (fun w => accepts m w v) = true) :
    Ready (applyRows v r) ∧
    ∀ i < 110, readRow i (applyRows v r) = calculate (readRow i v) r ∧
      Limited m (calculate (readRow i v) r) := by
  exact assemble (r:=r) (m:=m) (f:=fun w => value w v) (g:=fun i => quantized (readRow i v))
    (fun w hw => (accepted a (List.all_eq_true.mp h w hw)).2)

def zeroWord := 2^230 * bands
def signedSub (x y : Nat) := x + zeroWord - y
def withoutBorrow (x y : Nat) := diff (x + zeroWord) y 231

theorem safeWord {x} (a : Bound 231 x) : Safe x :=
  fun j hj => Nat.lt_trans (a j (by omega)) (by decide)

theorem zero_ok : Bound 231 zeroWord := by
  apply Block.bound (by decide)
  decide +kernel

theorem zero_read {i} (hi : i < 110) : decode zeroWord i = 0 := by
  rw [decode,zeroWord,constant _ _ (by decide) hi]
  rfl

theorem signedSub_ok {x y} (a : Bound 231 x) (b : Bound 231 y)
    (e : withoutBorrow x y = true) {i} (hi : i < 110) :
    decode (signedSub x y) i = decode x i - decode y i := by
  have q := (difference e (by decide) (safeWord b) hi).2
  rw [safe_add (safeWord a) (safeWord zero_ok) hi,zeroWord,constant _ _ (by decide) hi] at q
  unfold signedSub zeroWord decode
  omega

def joined (xs ys : List Nat) := List.zipWith signedSub xs ys
def validDiff (m : Nat) (xs ys : List Nat) :=
  (List.zipWith withoutBorrow xs ys).all id && (joined xs ys).all (tight m)

theorem join_ok {xs ys m} (a : Ready xs) (b : Ready ys)
    (h : validDiff m xs ys = true) :
    Ready (joined xs ys) ∧
    ∀ i < 110, readRow i (joined xs ys) = List.zipWith (·-·) (readRow i xs) (readRow i ys) ∧
      Limited m (readRow i (joined xs ys)) := by
  have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  refine ⟨fun x hx => (tight_ok (q x hx)).1,?_⟩
  intro i hi
  constructor
  · have c := (Bool.and_eq_true_iff.mp h).1
    apply List.ext_getElem
    · simp only [readRow,joined,List.length_zipWith,List.length_map]
    · intro j hj ht
      have k : j < min xs.length ys.length := by
        simpa only [readRow,List.length_map,joined,List.length_zipWith] using hj
      have g : j < (List.zipWith withoutBorrow xs ys).length := by simpa using k
      have u := List.all_eq_true.mp c _ (List.getElem_mem g)
      simp only [id,List.getElem_zipWith] at u
      simp only [readRow,joined,List.getElem_map,List.getElem_zipWith]
      exact signedSub_ok (a _ (List.getElem_mem _)) (b _ (List.getElem_mem _)) u hi
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (tight_ok (q z hz)).2 i hi

def pad (v : List Nat) := v ++ List.replicate 8 zeroWord
theorem padded {v} (a : Ready v) : Ready (pad v) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact a x h
  · have e : x = zeroWord := (List.mem_replicate.mp h).2
    exact e.symm ▸ zero_ok

theorem padRow {i} (hi : i < 110) (v) :
    readRow i (pad v) = readRow i v ++ List.replicate 8 (0:Int) := by
  simp only [pad,readRow,List.map_append,List.map_replicate,zero_read hi]

#print axioms join_ok
end Joint104.Literal.ControlPack
