import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Packed
open Quantized

/-- The two alternative polynomials occupy consecutive 96-bit words. -/
def base : Nat := 2^96
def block (x y t : Nat) := Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft t 96)) 96)
def column (f : Q → Nat) : List Row → Nat
  | [] => 0
  | r::rs => block (f r.1) (f r.2) (column f rs)

theorem block_eq (x y t : Nat) : block x y t = x + base*(y+base*t) := by
  change x + ((y + (t <<< 96)) <<< 96) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_comm t,Nat.mul_comm _ (2^96)]
  rfl

theorem affine (a b c p q r n : Nat) :
    block a b c + n * block p q r = block (a+n*p) (b+n*q) (c+n*r) := by
  simp only [block_eq,Nat.mul_add]
  rw [Nat.mul_left_comm n base q,Nat.mul_left_comm n base (base*r),
      Nat.mul_left_comm n base r]
  ac_rfl

theorem commute (a b c p q r x y z n : Nat) :
    horner (block a b c) (block p q r) (block x y z) n =
      block (horner a p x n) (horner b q y n) (horner c r z n) := by
  change block a b c + n * (block p q r + n * block x y z) = _
  rw [affine,affine]
  rfl

def side (ng : Bool) := bif ng then Q.neg else Q.pos
def poly (rs : List Row) (n : Nat) (ng : Bool) :=
  horner (column Q.a rs) (column (side ng) rs) (column Q.c rs) n

theorem poly_cons (r : Row) (rs : List Row) (n : Nat) (ng : Bool) :
    poly (r::rs) n ng =
      block (Sweep.raw n ng r.1) (Sweep.raw n ng r.2) (poly rs n ng) := by
  unfold poly
  rw [column,column,column,commute]
  cases ng <;> rfl

def safe (m : Nat) (q : Q) :=
  Nat.ble (horner q.a (Sweep.mx q.pos q.neg) q.c m) (base-1)
def check (m : Nat) (rs : List Row) :=
  rs.all fun r => safe m r.1 && safe m r.2

theorem safe_bound {q : Q} {m n : Nat} (h : safe m q = true) (le : n ≤ m) (ng : Bool) :
    Sweep.raw n ng q < base := by
  have hk := Nat.ble_eq.mp h
  rw [Sweep.mx_eq] at hk
  have hl : (bif ng then q.neg else q.pos) ≤ max q.pos q.neg := by
    cases ng
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have hu : horner q.a (max q.pos q.neg) q.c m < base :=
    Nat.lt_of_le_of_lt hk (by decide)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul le (Nat.add_le_add hl (Nat.mul_le_mul_right _ le))) _) hu

def word (v d i : Nat) :=
  let t := Nat.shiftRight v (Nat.mul 192 i)
  Nat.sub (Sweep.mx (Nat.mod t base) (Nat.mod (Nat.shiftRight t 96) base)) d

theorem first {a b : Nat} (ha : a < base) (hb : b < base) (t d : Nat) :
    word (block a b t) d 0 = Nat.sub (Sweep.mx a b) d := by
  change Nat.sub (Sweep.mx (block a b t % base) ((block a b t >>> 96)%base)) d = _
  rw [block_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.shiftRight_eq_div_pow]
  have pos : base > 0 := by decide
  change Nat.sub (Sweep.mx a (((a+base*(b+base*t))/base)%base)) d = _
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ha,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

theorem rest {a b : Nat} (ha : a < base) (hb : b < base) (t d i : Nat) :
    word (block a b t) d (i+1) = word t d i := by
  have pos : base > 0 := by decide
  have h : block a b t >>> 192 = t := by
    rw [show 192 = 96+96 from rfl,Nat.shiftRight_add,block_eq,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    change (a+base*(b+base*t))/base/base = t
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ha,Nat.zero_add,
        Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hb,Nat.zero_add]
  have e : block a b t >>> (192*(i+1)) = t >>> (192*i) := by
    rw [Nat.mul_succ,Nat.add_comm,Nat.shiftRight_add,h]
  exact congrArg (fun v => Nat.sub (Sweep.mx (Nat.mod v base)
    (Nat.mod (Nat.shiftRight v 96) base)) d) e

theorem lookup {m n rs} (h : check m rs = true) (le : n ≤ m) (ng : Bool)
    (i : Nat) (hi : i < rs.length) :
    word (poly rs n ng) (horner bias bias bias n) i = Sweep.read n ng rs[i] := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [check,List.all_cons,Bool.and_eq_true] at h
    have a := safe_bound h.1.1 le ng
    have b := safe_bound h.1.2 le ng
    rw [poly_cons]
    cases i with
    | zero => exact first a b _ _
    | succ i =>
      rw [rest a b,List.getElem_cons_succ]
      exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

def peak (v d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Sweep.mx (word v d i) (peak v d i)
def area (v d : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (w (word v d i)) (area v d w i)

theorem peak_eq (v d k : Nat) :
    peak v d k = greatest ((List.range k).map (word v d)) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [peak,Sweep.mx_eq,ih,List.range_succ,List.map_append]
    unfold greatest
    rw [List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil,Nat.max_comm]

theorem area_eq (v d : Nat) (w : Nat → Nat) (k : Nat) :
    area v d w k = (((List.range k).map (word v d)).map w).sum := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [area,ih,List.range_succ,List.map_append,List.map_append,
      List.sum_append_nat,List.map_singleton,List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_comm]
    rfl

theorem projection {m n rs} (h : check m rs = true) (le : n ≤ m) (ng : Bool) :
    (List.range rs.length).map (word (poly rs n ng) (horner bias bias bias n)) =
      rs.map (Sweep.read n ng) := by
  apply List.ext_getElem
  · simp
  · intro i a b
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    exact lookup h le ng i (by simpa using b)

def fast (s : Int) (w : Nat → Nat) (rs : List Row) :=
  let n := s.natAbs
  let ng := decide (s < 0)
  let v := poly rs n ng
  let d := horner bias bias bias n
  let tr := match rs with
    | [] => 0
    | x::xs =>
      let a := w (Sweep.read n ng x)
      let b := w (Sweep.read n ng (xs.getLastD x))
      Nat.sub (Nat.sub (Nat.mul 2 (area v d w rs.length)) a) b
  (peak v d rs.length,tr)

theorem fast_eq {m rs} (h : check m rs = true) (s : Int) (le : s.natAbs ≤ m)
    (w : Nat → Nat) :
    fast s w rs = (greatest (rs.map (sample s)),trapezoid ((rs.map (sample s)).map w)) := by
  have read : Sweep.read s.natAbs (decide (s < 0)) = sample s := funext (Sweep.read_eq s)
  have proj := projection h le (decide (s < 0))
  rw [read] at proj
  have summed : area (poly rs s.natAbs (decide (s < 0)))
      (horner bias bias bias s.natAbs) w rs.length =
      Sweep.sum s.natAbs (decide (s < 0)) w rs := by
    rw [area_eq,proj,Sweep.sum_eq]
  simp only [fast,peak_eq,proj,summed,← Sweep.total_eq]
  cases rs <;> rfl

def sweep (m b t : Nat) (rs : List Row) (f : Nat → Nat) (i : Nat) :=
  let s := (i : Int)-m
  if s.natAbs ≤ m then fast s (Flat.blend t f b) rs else run m b rs f i

theorem correct {d ps rs t f m} (h : test d ps rs = true) (ok : Flat.Fits t f)
    (hc : check m rs = true) (b : Nat) :
    scan m d b ps f = sweep m b t rs f := by
  rw [scan_eq h]
  funext i
  simp only [sweep]
  split
  · rw [fast_eq hc _ (by assumption),Flat.blend_eq ok]
    rfl
  · rfl
end Joint104.Literal.AngularCompletion.Packed
