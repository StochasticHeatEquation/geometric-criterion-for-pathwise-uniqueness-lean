import Unified.Joint104.ScanGrid
namespace Joint104.Literal.AngularCompletion

def scan (m d b : Nat) (ps : List Node) (f : Nat → Nat) (i : Nat) :=
  let vs := values d ps ((i : Int)-m)
  (greatest vs,trapezoid (vs.map (weight f b)))

def terminal (x : Angle) (d b : Nat) (stats : List (Nat × Nat)) :=
  let peak := greatest (stats.map Prod.fst)
  0 < x.ad ∧ bits peak = b ∧ if x.j*peak = 0 then
    x.a*2^281 = x.ad*2^d*peak ∧ x.s = 0
  else
    x.a*2^281 = x.ad*2^d*2^b ∧ x.s = reflected (stats.map Prod.snd)
instance (x d b stats) : Decidable (terminal x d b stats) := by unfold terminal; infer_instance

theorem finish {x m d b ps f stats}
    (hd : degree m ps = d)
    (hs : (List.range (2*m+1)).map (scan m d b ps f) = stats)
    (ht : terminal x d b stats) :
    result x m ps f := by
  subst d stats
  simp only [terminal,List.map_map,Function.comp_def,scan] at ht
  simp only [result,List.map_map,Function.comp_def]
  rw [ht.2.1]
  exact ⟨ht.1,ht.2.2⟩

theorem append_map {α β : Type} {xs ys : List α} {f : α → β} {a c : List β}
    (h : xs.map f = a) (j : ys.map f = c) : (xs ++ ys).map f = a ++ c := by
  rw [List.map_append,h,j]
end Joint104.Literal.AngularCompletion

namespace Joint104.Literal.AngularCompletion.Quantized
open Fixed

/-- Natural lanes for the constant, the two directed linear terms, and the square.
    The negative-shift lane includes the sign of the shift but no factor of |s|. -/
structure Q where
  a : Nat
  pos : Nat
  neg : Nat
  c : Nat

abbrev Row := Q × Q
def bias : Nat := 2^80
def denorm (v : Nat) : Int := v - (bias : Int)

def valid (d : Nat) (p : Poly) (q : Q) :=
  denorm q.a = up (p.a.hi*2^57) (2^d) ∧
  denorm q.pos = up (p.b.hi*2^57) (2^d) ∧
  denorm q.neg = -(p.b.lo*2^57/2^d) ∧
  denorm q.c = up (p.c.hi*2^57) (2^d)
instance (d p q) : Decidable (valid d p q) := by unfold valid; infer_instance

def horner (a b c n : Nat) := Nat.add a (Nat.mul n (Nat.add b (Nat.mul n c)))
def eval (q : Q) (n : Nat) (negative : Bool) :=
  Nat.sub (horner q.a (if negative then q.neg else q.pos) q.c n) (horner bias bias bias n)

theorem lane (a b c n : Nat) :
    Nat.sub (horner a b c n) (horner bias bias bias n) =
    (denorm a + n*(denorm b + n*denorm c)).toNat := by
  change (a+n*(b+n*c))-(bias+n*(bias+n*bias)) = _
  rw [← Int.toNat_sub]
  simp only [denorm,Int.natCast_add,Int.natCast_mul,Int.mul_sub,Int.mul_add]
  omega

theorem eval_eq {d p q} (h : valid d p q) (s : Int) :
    eval q s.natAbs (decide (s < 0)) = (atShift d s p).toNat := by
  simp only [eval,atShift]
  rw [lane,h.1,h.2.2.2]
  by_cases neg : s < 0
  · rw [if_pos neg,if_pos (decide_eq_true neg),h.2.2.1]
    have hs : (s.natAbs : Int) = -s := by omega
    simp only [hs,Int.neg_mul,← Int.neg_add,Int.mul_neg,Int.neg_neg]
  · rw [if_neg neg,if_neg (by simp [neg]),h.2.1]
    have hs : (s.natAbs : Int) = s := by omega
    rw [hs]

def sample (s : Int) (r : Row) :=
  let n := s.natAbs
  let neg := decide (s < 0)
  max (eval r.1 n neg) (eval r.2 n neg)

def accepts (d : Nat) (z : Node × Row) := decide (valid d z.1.1 z.2.1 ∧ valid d z.1.2 z.2.2)

def test (d : Nat) : List Node → List Row → Bool
  | [],[] => true
  | p::ps,r::rs => accepts d (p,r) && test d ps rs
  | _,_ => false

theorem clamp (x y : Int) : (max x y).toNat = max x.toNat y.toNat := by omega

theorem sameSample {d : Nat} (s : Int) (p : Node) (r : Row)
    (x : valid d p.1 r.1) (y : valid d p.2 r.2) :
    (max (atShift d s p.1) (atShift d s p.2)).toNat = sample s r := by
  simp only [sample]
  rw [eval_eq x s,eval_eq y s,clamp]

theorem values_eq {d ps rs} (h : test d ps rs = true) (s : Int) :
    values d ps s = rs.map (sample s) := by
  induction ps generalizing rs with
  | nil => cases rs <;> simp [test,values] at *
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have ht := (Bool.and_eq_true (accepts d (p,r)) (test d ps rs)).mp h
      have hv := ht.1
      unfold accepts at hv
      have hs := of_decide_eq_true hv
      have a := sameSample s p r hs.1 hs.2
      have b := ih ht.2
      unfold values at b ⊢
      rw [List.map_cons,List.map_cons,a,b]

def run (m b : Nat) (rs : List Row) (f : Nat → Nat) (i : Nat) :=
  let vs := rs.map (sample ((i : Int)-m))
  (greatest vs,trapezoid (vs.map (weight f b)))

theorem scan_eq {d ps rs} (h : test d ps rs = true) (m b f) :
    scan m d b ps f = run m b rs f := by
  funext i
  simp only [scan,run,values_eq h]
end Joint104.Literal.AngularCompletion.Quantized

namespace Joint104.Literal.AngularCompletion
def fastWeight (f : Nat → Nat) (b v : Nat) :=
  if v = 0 then 131072*f 0 else weight f b v

theorem fastWeight_eq (f : Nat → Nat) (b : Nat) : weight f b = fastWeight f b := by
  funext v
  by_cases h : v = 0
  · subst v
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    have hz : (2^b-1)/2^b = 0 := Nat.div_eq_of_lt (by omega)
    simp [weight,fastWeight,hz]
  · simp [fastWeight,h]

def fastRun (m b : Nat) (rs : List Quantized.Row) (f : Nat → Nat) (i : Nat) :=
  let vs := rs.map (Quantized.sample ((i : Int)-m))
  (greatest vs,trapezoid (vs.map (fastWeight f b)))

theorem fastRun_eq {d ps rs} (h : Quantized.test d ps rs = true) (m b f) :
    scan m d b ps f = fastRun m b rs f := by
  rw [Quantized.scan_eq h]
  funext i
  simp only [Quantized.run,fastRun,fastWeight_eq]
end Joint104.Literal.AngularCompletion

namespace Joint104.Literal.AngularCompletion.Flat
open Angular

/-- Every visible word still comes from the original proof-carrying grid. -/
def Agrees (t : Nat) {j s k} (g : Grid j s k) :=
  ∀ i, s ≤ i → i < s+k → unpack t i = g.pick i

def extract (t s k : Nat) := (t >>> (29*s)) % 2^(29*k)

theorem high (m n k r : Nat) (hn : 0 < n) (d : r ∣ k) :
    m/n % r = (m%(n*k))/n % r := by
  calc
    m/n % r = (m%(n*k) + n*k*(m/(n*k)))/n % r := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ hn]
      obtain ⟨a,ha⟩ := d
      rw [ha,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem subword (t s k i : Nat) (lo : s ≤ i) (hi : i < s+k) :
    unpack t i = unpack (extract t s k) (i-s) := by
  unfold unpack extract
  have h : 29*i = 29*s + 29*(i-s) := by rw [← Nat.mul_add,Nat.add_sub_of_le lo]
  have e : i-s < k := Nat.lt_of_add_lt_add_left (by rw [Nat.add_sub_of_le lo]; exact hi)
  have le := Nat.mul_le_mul_left 29 (Nat.le_of_lt e)
  have gap : 29 ≤ 29*k-29*(i-s) := by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ e
  rw [h,Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (t >>> (29*s)),
    Nat.shiftRight_eq_div_pow (_ % _)]
  have split : 2^(29*k) = 2^(29*(i-s)) * 2^(29*k-29*(i-s)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le le]
  rw [split]
  exact high _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_dvd_pow 2 gap)

theorem leaf {j s k w t : Nat} {h : checkSlice j s k w = true}
    (eq : extract t s k = w) : Agrees t (slice j s k w h) := by
  intro i lo hi
  change unpack t i = unpack w (i-s)
  rw [subword t s k i lo hi,eq]

theorem link {j s k n t : Nat} {a : Grid j s k} {b : Grid j (s+k) n}
    (ha : Agrees t a) (hb : Agrees t b) : Agrees t (merge a b) := by
  intro i lo hi
  change unpack t i = if i < s+k then a.pick i else b.pick i
  split
  · exact ha _ lo (by assumption)
  · exact hb _ (by omega) (by omega)

def Fits (t : Nat) (f : Nat → Nat) := ∀ i, i ≤ 8192 → unpack t i = f i

theorem fits {t j : Nat} {g : Grid j 0 8193} (h : Agrees t g) : Fits t g.pick :=
  fun i hi => h i (Nat.zero_le _) (by omega)

theorem pair {t f} (h : Fits t f) (i : Nat) (hi : i ≤ 8191) :
    (t >>> (29*i)) % 536870912 = f i ∧
    ((t >>> (29*i)) >>> 29) % 536870912 = f (min (i+1) 8192) := by
  refine ⟨h i (by omega),?_⟩
  rw [Nat.min_eq_left (by omega),← h (i+1) (by omega)]
  unfold unpack
  rw [Nat.mul_succ,Nat.shiftRight_add]
def mix (t : Nat) (f : Nat → Nat) (i r : Nat) :=
  bif Nat.ble i 8191 then
    let z := Nat.shiftRight t (Nat.mul 29 i)
    Nat.add (Nat.mul (Nat.sub 131072 r) (Nat.mod z 536870912))
      (Nat.mul r (Nat.mod (Nat.shiftRight z 29) 536870912))
  else (131072-r)*f i + r*f (min (i+1) 8192)

theorem mix_eq {t f} (h : Fits t f) (i r : Nat) :
    mix t f i r = (131072-r)*f i + r*f (min (i+1) 8192) := by
  unfold mix
  cases e : Nat.ble i 8191 with
  | false => rfl
  | true =>
    have q := pair h i (Nat.ble_eq.mp e)
    change (131072-r)*((t >>> (29*i)) % 536870912) +
      r*(((t >>> (29*i)) >>> 29)%536870912) = _
    rw [q.1,q.2]


def engine (g : Nat → Nat → Nat) (b v : Nat) :=
  let p := Nat.pow 2 b
  let u := Nat.div (Nat.sub (Nat.add (Nat.mul v 1073741824) p) 1) p
  g (Nat.div u 131072) (Nat.mod u 131072)

def standard (f : Nat → Nat) (i r : Nat) := (131072-r)*f i + r*f (min (i+1) 8192)

theorem engine_eq (f : Nat → Nat) (b : Nat) :
    engine (standard f) b = weight f b := by
  funext v
  rfl

def skip (g : Nat → Nat) (v : Nat) := bif Nat.beq v 0 then g 0 else g v

theorem skip_eq (g : Nat → Nat) : skip g = g := by
  funext v
  cases v <;> rfl

def blend (t : Nat) (f : Nat → Nat) (b : Nat) := skip (engine (mix t f) b)

theorem blend_eq {t f} (h : Fits t f) (b : Nat) :
    blend t f b = weight f b := by
  have he : mix t f = standard f := funext fun i => funext (mix_eq h i)
  rw [blend,skip_eq,he,engine_eq]
end Joint104.Literal.AngularCompletion.Flat

namespace Joint104.Literal.AngularCompletion.Sweep
open Quantized

def mx (a b : Nat) := Nat.add a (Nat.sub b a)

theorem mx_eq (a b : Nat) : mx a b = max a b := by
  change a + (b-a) = max a b
  omega

def raw (n : Nat) (ng : Bool) (q : Q) :=
  horner q.a (bif ng then q.neg else q.pos) q.c n

/-- Subtract the common offset once, after comparing the two numerators. -/
def read (n : Nat) (ng : Bool) (x : Row) :=
  Nat.sub (mx (raw n ng x.1) (raw n ng x.2)) (horner bias bias bias n)

theorem clip (a b c : Nat) : Nat.sub (max a b) c = max (Nat.sub a c) (Nat.sub b c) := by
  change max a b - c = max (a-c) (b-c)
  omega

theorem read_eq (s : Int) (x : Row) :
    read s.natAbs (decide (s < 0)) x = sample s x := by
  unfold read sample
  rw [mx_eq]
  cases decide (s < 0) <;> simp only [eval,raw,cond_true,cond_false,if_true,if_false,
    Bool.false_eq_true] <;> exact clip _ _ _

def highest (n : Nat) (ng : Bool) : List Row → Nat
  | [] => 0
  | x::xs => mx (read n ng x) (highest n ng xs)

def sum (n : Nat) (ng : Bool) (w : Nat → Nat) : List Row → Nat
  | [] => 0
  | x::xs => Nat.add (w (read n ng x)) (sum n ng w xs)

theorem greatest_cons (a : Nat) (xs : List Nat) :
    greatest (a::xs) = max a (greatest xs) := by
  unfold greatest
  rw [List.foldl_cons,Nat.max_comm 0,List.foldl_assoc]

theorem highest_eq (s : Int) (rs : List Row) :
    highest s.natAbs (decide (s < 0)) rs = greatest (rs.map (sample s)) := by
  induction rs with
  | nil => rfl
  | cons x xs ih => rw [highest,mx_eq,read_eq,ih,List.map_cons,greatest_cons]

theorem sum_eq (s : Int) (w : Nat → Nat) (rs : List Row) :
    sum s.natAbs (decide (s < 0)) w rs = ((rs.map (sample s)).map w).sum := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,read_eq,ih,List.map_cons,List.map_cons,List.sum_cons]
    rfl

def total (n : Nat) (ng : Bool) (w : Nat → Nat) (rs : List Row) :=
  match rs with
  | [] => 0
  | x::xs =>
    let a := w (read n ng x)
    let b := w (read n ng (xs.getLastD x))
    Nat.sub (Nat.sub (Nat.mul 2 (sum n ng w rs)) a) b

theorem total_eq (s : Int) (w : Nat → Nat) (rs : List Row) :
    total s.natAbs (decide (s < 0)) w rs = trapezoid ((rs.map (sample s)).map w) := by
  cases rs with
  | nil => rfl
  | cons x xs =>
    rw [total,sum_eq,read_eq,read_eq,trapezoid,List.map_cons,List.map_cons,List.headD_cons,
      List.getLastD_cons,List.getLastD_map,List.getLastD_map]
    rfl

def sweep (m b t : Nat) (rs : List Row) (f : Nat → Nat) (i : Nat) :=
  let s := (i : Int)-m
  let n := s.natAbs
  let neg := decide (s < 0)
  (highest n neg rs,total n neg (Flat.blend t f b) rs)

theorem correct {d ps rs t f} (h : test d ps rs = true) (ok : Flat.Fits t f) (m b : Nat) :
    scan m d b ps f = sweep m b t rs f := by
  rw [scan_eq h]
  funext i
  simp only [run,sweep,highest_eq,total_eq,Flat.blend_eq ok]
end Joint104.Literal.AngularCompletion.Sweep

namespace Joint104.Literal.AngularCompletion.Recurrence

/-- Accumulate adjacent endpoint contributions, carrying one boundary value. -/
def sweep (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => a + b + sweep b bs

theorem invariant (a : Nat) (xs : List Nat) :
    sweep a xs + xs.getLastD a = a + 2*xs.sum := by
  induction xs generalizing a with
  | nil => simp [sweep]
  | cons b bs ih =>
    rw [sweep,List.getLastD_cons,List.sum_cons]
    have h := ih b
    omega

theorem trapezoid_eq (a : Nat) (xs : List Nat) :
    trapezoid (a::xs) = sweep a xs := by
  rw [trapezoid,List.sum_cons,List.headD_cons,List.getLastD_cons]
  have h := invariant a xs
  omega

theorem append (a : Nat) (xs ys : List Nat) :
    sweep a (xs ++ ys) = sweep a xs + sweep (xs.getLastD a) ys := by
  induction xs generalizing a with
  | nil => simp [sweep]
  | cons b bs ih => rw [List.cons_append,sweep,sweep,List.getLastD_cons,ih]; omega

/-- The pair at shift i-m uses exactly the opposite shift m-i. -/
theorem partner (m : Nat) (f : Int → Nat) (i : Nat)
    (hi : i < 2*m+1) :
    let xs := (List.range (2*m+1)).map (fun k : Nat => f ((k : Int)-m))
    (List.zipWith (· + ·) xs xs.reverse)[i]? =
      some (f ((i : Int)-m) + f ((m : Int)-i)) := by
  intro xs
  have len : xs.length = 2*m+1 := by simp [xs]
  have h : i < (List.zipWith (· + ·) xs xs.reverse).length := by simp [len,hi]
  rw [List.getElem?_eq_getElem h,List.getElem_zipWith,List.getElem_reverse]
  simp only [xs,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  rw [show (((2*m+1-1-i : Nat) : Int)-m) = (m : Int)-i by omega]

/-- The unrounded integer polynomial admits a constant second difference.
    Choose the appropriate directed lane once on each half-axis. -/
def poly (a b c : Int) (n : Nat) := a + n*(b+n*c)
theorem advance (a b c : Int) (n : Nat) :
    poly a b c (n+1) = poly a b c n + (b + (2*(n : Int)+1)*c) := by
  simp only [poly,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,Int.one_mul,
    Int.mul_assoc]
  omega


def adjacent : List Nat → Nat
  | [] => 0
  | a :: xs => sweep a xs

theorem adjacent_eq (xs : List Nat) : trapezoid xs = adjacent xs := by
  cases xs with
  | nil => rfl
  | cons a xs => exact trapezoid_eq a xs

def total (d b : Nat) (ps : List Node) (f : Nat → Nat) (s : Int) :=
  adjacent ((values d ps s).map (weight f b))

def pairs (stats : List (Nat × Nat)) :=
  let ts := stats.map Prod.snd
  List.zipWith (· + ·) ts ts.reverse

theorem from_scan {m d b ps f stats}
    (h : (List.range (2*m+1)).map (scan m d b ps f) = stats)
    (i : Nat) (hi : i < 2*m+1) :
    (pairs stats)[i]? = some (total d b ps f ((i : Int)-m) + total d b ps f ((m : Int)-i)) := by
  subst stats
  simp only [pairs,List.map_map,Function.comp_def,scan,adjacent_eq]
  exact partner m (total d b ps f) i hi

open Quantized

theorem lane_advance (q : Q) (neg : Bool) (n : Nat) :
    eval q (n+1) neg =
      let b := denorm (if neg then q.neg else q.pos)
      let c := denorm q.c
      (poly (denorm q.a) b c n + (b+(2*(n : Int)+1)*c)).toNat := by
  unfold eval
  rw [lane]
  exact congrArg Int.toNat (advance _ _ _ _)

end Joint104.Literal.AngularCompletion.Recurrence

#print axioms Joint104.Literal.AngularCompletion.finish
#print axioms Joint104.Literal.AngularCompletion.Sweep.correct
