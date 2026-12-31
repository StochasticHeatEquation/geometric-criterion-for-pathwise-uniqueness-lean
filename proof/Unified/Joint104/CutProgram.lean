import Unified.Joint104.Lanes
import Unified.Joint104.Orders
import Unified.Joint104.Product

-- Cutoff
namespace Joint104.Literal.Cut
open Lanes

structure Data where
  a : List (List Int)
  e : Int
  ma : Int
  b : List (List Int)
  f : Int
  mb : Int
  extra : List Int

def radius (d : Data) (n : Nat) :=
  1 + Fixed.up ((n:Int)*(d.e*d.mb+d.f*d.ma+d.e*d.f)) Fixed.S

def atD (xs : List α) (i : Nat) (a : α) := xs[i]?.getD a

def dot : List Int → List Int → Int
  | x::xs,y::ys => x*y + dot xs ys
  | _,_ => 0

def computed (d : Data) (r : Local.Input) (b : Box) (u k : Nat) : Int :=
  let a := atD d.a u []
  let v := atD d.b k []
  let center := dot a v / Fixed.S
  let upper := Fixed.up (center + radius d (b.nx*b.nb)) (2^186)
  upper + ((r.charge:Int)-r.deduction) + atD d.extra k 0 + (if k = 0 then 1024 else 0)

def dominates (x : Nat) (b : Box) (u k : Nat) (c : Int) :=
  let i : Int := u/b.nb
  let j : Int := u%b.nb
  let n : Int := (b.nx:Int)-1
  let m : Int := (b.nb:Int)-1
  n*m*c ≤ (n-i)*((m-j)*value x k+j*value x (15+k))+
    i*((m-j)*value x (30+k)+j*value x (45+k))

instance (x b u k c) : Decidable (dominates x b u k c) := by unfold dominates; infer_instance

def sizeOK (n : Nat) (m : Int) (xs : List Int) :=
  xs.length == n && xs.all (fun x => decide (-m ≤ x ∧ x ≤ m))

def shape (d : Data) (r : Local.Input) (b : Box) (l : Leaf) :=
  let n := b.nx*b.nb
  (r.id == b.id && b.id == l.box && l.panel == 0 && l.ordinal == 0 &&
   decide (1 < b.nx ∧ 1 < b.nb ∧ r.deduction ≤ r.charge ∧ 0 ≤ d.e ∧ 0 ≤ d.f ∧
     radius d n < 2^186) && d.a.length == n && d.a.all (sizeOK n d.ma) &&
   d.b.length == 15 && d.b.all (sizeOK n d.mb) && d.extra.length == 15 &&
   l.layers.length == 22 && l.layers.all (fun x => x == atLayer l.layers 0))

def test (d : Data) (r : Local.Input) (b : Box) (l : Leaf) :=
  shape d r b l &&
  (List.range (b.nx*b.nb)).all fun u => (List.range 15).all fun k =>
    decide (dominates (atLayer l.layers 0) b u k (computed d r b u k))

def Valid (d : Data) (r : Local.Input) (b : Box) (l : Leaf) :=
  shape d r b l = true ∧ ∀ h < 22, ∀ u < b.nx*b.nb, ∀ k < 15,
    dominates (atLayer l.layers h) b u k (computed d r b u k)

theorem valid_of_test {d r b l} (a : test d r b l = true) : Valid d r b l := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at a
  refine ⟨a.1,?_⟩
  have h := a.1
  simp only [shape,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro i hi u hu k hk
  have t : i < l.layers.length := by rw [h.1.2]; exact hi
  have g : atLayer l.layers i = atLayer l.layers 0 := by
    simp only [atLayer,List.getElem?_eq_getElem t,Option.getD_some]
    exact h.2 _ (List.getElem_mem t)
  rw [g]
  exact a.2 u hu k hk
#print axioms valid_of_test
end Joint104.Literal.Cut

-- Transform
namespace Joint104.Literal.Transform
open Block
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
def terms (i : Nat) (as' ws : List Nat) : List Int :=
  (as'.zip ws).map fun p => (p.2:Int) * ((digit p.1 i:Int)-2^230)

theorem lim_step {w a t v : Nat} {x : Int}
    (h : (t:Int) = x + (v:Int)*2^230) :
    ((w*a+t:Nat):Int) = (w:Int)*((a:Int)-2^230)+x+((w+v:Nat):Int)*2^230 := by
  rw [Int.natCast_add,Int.natCast_mul,h,Int.natCast_add,Int.add_mul,Int.mul_sub]
  omega

theorem lim_mul {a w v : Nat} (h : a ≤ w*2^231) (l : w+v < 2^250) : a < B := by
  unfold B
  omega

theorem lim_add {a b w v : Nat} (h : a ≤ w*2^231) (g : b ≤ v*2^231) :
    a+b ≤ (w+v)*2^231 := by
  rw [Nat.add_mul]
  exact Nat.add_le_add h g

theorem dot_exact {as' ws : List Nat} (m : ∀ a ∈ as', Bound 231 a)
    (l : as'.length = ws.length) (s : ws.sum < 2^250) (i) (hi : i < 247) :
    digit (dot as' ws) i ≤ ws.sum*2^231 ∧
    (digit (dot as' ws) i : Int) = (terms i as' ws).sum + (ws.sum : Int)*2^230 := by
  induction as' generalizing ws i with
  | nil => cases ws <;> simp [dot,digit,terms] at *
  | cons a xs ih =>
    cases ws with
    | nil => simp at l
    | cons w ys =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [List.sum_cons] at s
      have b := m a List.mem_cons_self
      have t := ih (fun x hx => m x (List.mem_cons_of_mem _ hx)) l (by omega)
      have u (j) (hj : j < 247) : w*digit a j ≤ w*2^231 :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt (b j hj))
      have z (j) (hj : j < 247) : digit (w*a) j = w*digit a j := by
        apply digit_mul
        intro k hk
        exact lim_mul (u k (by omega)) s
      have d : digit (w*a + dot xs ys) i = digit (w*a) i + digit (dot xs ys) i := by
        apply digit_add
        intro j hj
        rw [z j (by omega)]
        exact lim_mul (lim_add (u j (by omega)) (t j (by omega)).1) (v:=0) (by simpa using s)
      rw [dot,d,z i hi,List.sum_cons]
      constructor
      · exact lim_add (u i hi) (t i hi).1
      · exact lim_step (t i hi).2

def corrected (i : Nat) (vs ws : List Nat) : List Int :=
  (vs.zip ws).map fun p => ((p.2:Int)-2^240)*((digit p.1 i:Int)-2^230)

theorem unbias {vs ws : List Nat} (i : Nat) (l : vs.length = ws.length) :
    (corrected i vs ws).sum =
      (terms i vs ws).sum - 2^240*(terms i vs (List.replicate vs.length 1)).sum := by
  induction vs generalizing ws with
  | nil => simp [corrected,terms]
  | cons a xs ih =>
    cases ws with
    | nil => simp at l
    | cons w ys =>
      have t := ih (by simpa using l : xs.length = ys.length)
      unfold corrected terms at *
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.length_cons,
        List.replicate_succ,Int.sub_mul,Int.natCast_one,Int.one_mul,Int.mul_add] at t ⊢
      omega

def center (p q u n j : Nat) : Int :=
  (digit p j : Int) - (u:Int)*2^230 - 2^240*((digit q j : Int) - (n:Int)*2^230)

theorem centered {vs ws : List Nat} (h : ∀ v ∈ vs, Bound 231 v)
    (l : vs.length = ws.length) (s : ws.sum < 2^250) (n : vs.length < 2^250)
    (j) (hj : j < 247) :
    center (dot vs ws) (dot vs (List.replicate vs.length 1)) ws.sum vs.length j =
      (corrected j vs ws).sum := by
  have a := (dot_exact h l s j hj).2
  have b := (dot_exact (ws:=List.replicate vs.length 1) h (by simp) (by simpa using n) j hj).2
  simp at b
  unfold center
  rw [a,b,unbias j l]
  simp
#print axioms centered
end Joint104.Literal.Transform

-- CutBatch
namespace Joint104.Literal.Transform
open Block Lanes
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

structure Output where
  w : List Nat
  p : Nat
  u : Nat

structure Input where
  outputs : List Output
  v : List Nat
  q : Nat
  e : Int
  ma : Int
  f : Int
  mb : Int
  extra : List Int

def allowance (d : Input) := 1+Fixed.up
  ((d.v.length:Int)*(d.e*d.mb+d.f*d.ma+d.e*d.f)) Fixed.S

def finish (d : Input) (r : Local.Input) (k : Nat) (z : Int) :=
  Fixed.up (z/Fixed.S + allowance d) (2^186) +
  ((r.charge:Int)-r.deduction) + Cut.atD d.extra k 0 + (if k = 0 then 1024 else 0)

def bounded (d : Input) :=
  d.outputs.all (fun o => o.w.all fun w => decide (((w:Int)-2^240).natAbs ≤ d.ma)) &&
  d.v.all (fun v => (List.range 15).all fun j =>
    decide (((Block.digit v j:Int)-2^230).natAbs ≤ d.mb))

def header (d : Input) (r : Local.Input) (b : Box) (l : Leaf) :=
  bounded d && r.id == b.id && b.id == l.box && l.panel == 0 && l.ordinal == 0 &&
  decide (1 < b.nx ∧ 1 < b.nb ∧ r.deduction ≤ r.charge ∧ 0 ≤ d.e ∧ 0 ≤ d.f ∧
    allowance d < 2^186) && d.outputs.length == b.nx*b.nb && d.v.length == b.nx*b.nb &&
  d.extra.length == 15 && l.layers.length == 22 && l.layers.all (fun x => x == atLayer l.layers 0)

def productTest (vs : List Nat) (o : Output) :=
  o.w.length == vs.length && o.u == o.w.sum && decide (o.u < 2^250) && dot vs o.w == o.p

def columns (d : Input) :=
  d.v.all (small 231) && decide (d.v.length < 2^250) &&
  dot d.v (List.replicate d.v.length 1) == d.q && d.outputs.all (productTest d.v)

def result (d : Input) (r : Local.Input) (b : Box) (l : Leaf) :=
  d.outputs.zipIdx.all fun p => (List.range 15).all fun j =>
    decide (Cut.dominates (atLayer l.layers 0) b p.2 j
      (finish d r j (center p.1.p d.q p.1.u d.v.length j)))

theorem checked_center {d} (h : columns d = true) (o) (ho : o ∈ d.outputs) (j) (hj : j < 15) :
    center o.p d.q o.u d.v.length j = (corrected j d.v o.w).sum := by
  simp only [columns,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨a,n⟩,q⟩,p⟩ := h
  specialize p o ho
  simp only [productTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  rw [←p.2,←q,p.1.1.2]
  apply centered _ p.1.1.1.symm _ n j (by omega)
  · exact fun v hv => bound (by decide : 2^231 ≤ Block.B) (a v hv)
  · rw [←p.1.1.2]; exact p.1.2

def Valid (d : Input) (r : Local.Input) (b : Box) (l : Leaf) :=
  header d r b l = true ∧ columns d = true ∧
  ∀ i (hi : i < d.outputs.length), ∀ h < 22, ∀ j < 15,
    Cut.dominates (atLayer l.layers h) b i j
      (finish d r j (corrected j d.v d.outputs[i].w).sum)

theorem valid {d r b l} (a : header d r b l = true)
    (h : columns d = true) (z : result d r b l = true) : Valid d r b l := by
  refine ⟨a,h,?_⟩
  simp only [header,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at a
  simp only [result,List.all_eq_true,List.mem_range,decide_eq_true_eq] at z
  intro i hi k hk j hj
  have t : k < l.layers.length := by rw [a.1.2]; exact hk
  have g : atLayer l.layers k = atLayer l.layers 0 := by
    simp only [atLayer,List.getElem?_eq_getElem t,Option.getD_some]
    exact a.2 _ (List.getElem_mem t)
  rw [g,←checked_center h _ (List.getElem_mem hi) _ hj]
  exact z (d.outputs[i],i) (by simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hi]) j hj
#print axioms valid
end Joint104.Literal.Transform
