import Unified.Joint104.CutProgram

-- Split
namespace Joint104.Literal.Lanes

def line (j : Nat) (xs : List Nat) := xs.map (fun x => value x j)
def ceilMean (a b : Int) := - ((-a-b)/2)

theorem zip_sound {j : Nat} (hj : j < 60) {xs ys : List Nat}
    (hx : ∀ x ∈ xs, Fits x) (hy : ∀ y ∈ ys, Fits y) :
    (∀ z ∈ List.zipWith avg xs ys, Fits z) ∧
    line j (List.zipWith avg xs ys) = List.zipWith ceilMean (line j xs) (line j ys) := by
  induction xs generalizing ys with
  | nil => simp [line]
  | cons a xs ih =>
    cases ys with
    | nil => simp [line]
    | cons b ys =>
      simp only [List.forall_mem_cons] at hx hy
      obtain ⟨all,m⟩ := ih hx.2 hy.2
      simp only [List.zipWith_cons_cons,List.forall_mem_cons,line,List.map_cons,List.cons.injEq]
      exact ⟨⟨avg_fits a b,all⟩,midpoint hx.1 hy.1 hj,m⟩

def scalarSplit : Nat → List Int → List Int × List Int
  | 0,_ => ([],[])
  | n+1,xs =>
    let t := scalarSplit n (List.zipWith ceilMean xs xs.tail)
    (xs[0]?.getD 0 :: t.1,xs[n]?.getD 0 :: t.2)

theorem split_sound {j : Nat} (hj : j < 60) {xs : List Nat} (hx : ∀ x ∈ xs, Fits x)
    {n} (len : xs.length = n) :
    line j (divide n xs).1 = (scalarSplit n (line j xs)).1 ∧
    line j (divide n xs).2 = (scalarSplit n (line j xs)).2 := by
  induction n generalizing xs with
  | zero => simp [divide,scalarSplit,line]
  | succ n ih =>
    have t := zip_sound hj hx (ys:=xs.tail) (fun y hy => hx y (List.mem_of_mem_tail hy))
    have e : (adjacent xs).length = n := by simp [adjacent,len]
    have h := ih t.1 e
    have m : line j (adjacent xs) = List.zipWith ceilMean (line j xs) (line j xs).tail := by
      simpa only [line,adjacent,List.map_tail] using t.2
    unfold adjacent at m
    rw [m] at h
    have pos (k) (hk : k < xs.length) :
        value (atLayer xs k) j = (line j xs)[k]?.getD 0 := by
      simp [atLayer,line,List.getElem?_eq_getElem hk]
    rw [divide,scalarSplit]
    simp only [line,List.map_cons,List.cons.injEq]
    exact ⟨⟨pos 0 (by omega),h.1⟩,pos n (by omega),h.2⟩

#print axioms split_sound
end Joint104.Literal.Lanes

-- Terminals
namespace Joint104.Literal.Lanes

def Regular (xs : List Nat) (n : Nat) := xs.length = n ∧ ∀ x ∈ xs, Fits x

theorem divide_regular {n xs} (h : Regular xs n) :
    Regular (divide n xs).1 n ∧ Regular (divide n xs).2 n := by
  induction n generalizing xs with
  | zero => simp [divide,Regular]
  | succ n ih =>
    have adj : Regular (adjacent xs) n :=
      ⟨by simp [adjacent,h.1],(zip_sound (j:=0) (by decide) h.2 (ys:=xs.tail)
        (fun _ hh => h.2 _ (List.mem_of_mem_tail hh))).1⟩
    have m (k) (hk : k ≤ n) : Fits (atLayer xs k) := by
      have l : k < xs.length := h.1 ▸ (show k < n+1 by omega)
      simp only [atLayer,List.getElem?_eq_getElem l,Option.getD_some]
      exact h.2 _ (List.getElem_mem l)
    obtain ⟨⟨la,fa⟩,⟨lb,fb⟩⟩ := ih adj
    simp only [divide,Regular,List.length_cons,List.forall_mem_cons,la,lb]
    exact ⟨⟨trivial,m 0 (by omega),fa⟩,trivial,m n (by omega),fb⟩

end Joint104.Literal.Lanes

-- ParameterSplit
namespace Joint104.Literal.Parameter
open Lanes
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- A tensor is addressed by amplitude, x and beta. Each cell packs the coordinates. -/
abbrev Tensor := Nat → Nat → Nat → Nat
abbrev Scalar := Nat → Nat → Nat → Int
def project (j : Nat) (x : Tensor) : Scalar := fun h i k => value (x h i k) j
def size (b : Box) (beta : Bool) := if beta then b.nb else b.nx
def across (b : Box) (beta : Bool) := if beta then b.nx else b.nb

def strip {α : Type} (b : Box) (beta : Bool) (x : Nat → Nat → Nat → α) (h t : Nat) :=
  (List.range (size b beta)).map fun i => if beta then x h t i else x h i t

def pick {α : Type} (right : Bool) (pair : List α × List α) :=
  if right then pair.2.reverse else pair.1

def child (b : Box) (beta right : Bool) (x : Tensor) : Tensor := fun h i k =>
  let t := if beta then i else k
  let u := if beta then k else i
  atLayer (pick right (divide (size b beta) (strip b beta x h t))) u

def scalarChild (b : Box) (beta right : Bool) (x : Scalar) : Scalar := fun h i k =>
  let t := if beta then i else k
  let u := if beta then k else i
  ((pick right (scalarSplit (size b beta) (strip b beta x h t)))[u]?).getD 0

def Proper (b : Box) (x : Tensor) :=
  ∀ h < 22, ∀ i < b.nx, ∀ k < b.nb, Fits (x h i k)

theorem regular {b x} (p : Proper b x) (beta) {h t} (hh : h < 22) (ht : t < across b beta) :
    Regular (strip b beta x h t) (size b beta) := by
  refine ⟨by simp [strip],?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  simp only [List.mem_range] at hi
  cases beta <;> simp only [across,size,ite_false,ite_true,Bool.false_eq_true] at *
  · exact p _ hh _ hi _ ht
  · exact p _ hh _ ht _ hi

theorem chosen {n xs} (a : Regular xs n) (right) (j) (hj : j < 15) :
    Regular (pick right (divide n xs)) n ∧
    line j (pick right (divide n xs)) = pick right (scalarSplit n (line j xs)) := by
  have d := divide_regular a
  have s := split_sound (j:=j) (by omega) a.2 a.1
  cases right
  · exact ⟨d.1,s.1⟩
  · have r := congrArg List.reverse s.2
    refine ⟨⟨by simpa [pick] using d.2.1,fun _ h => d.2.2 _ (List.mem_reverse.mp h)⟩,?_⟩
    simpa [line,pick] using r

theorem one {b x} (p : Proper b x) (beta right) {h t u j} (hh : h < 22)
    (ht : t < across b beta) (hu : u < size b beta) (hj : j < 15) :
    let z := pick right (divide (size b beta) (strip b beta x h t))
    Fits (atLayer z u) ∧ value (atLayer z u) j =
      ((pick right (scalarSplit (size b beta) (strip b beta (project j x) h t)))[u]?).getD 0 := by
  have a := chosen (regular p beta hh ht) right j hj
  have eq : strip b beta (project j x) h t = line j (strip b beta x h t) := by
    cases beta <;> simp [strip,project,line,Function.comp_def]
  have lt := a.1.1.symm ▸ hu
  dsimp only
  rw [eq,←a.2]
  simp only [atLayer,line,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]
  exact ⟨a.1.2 _ (List.getElem_mem lt),trivial⟩

theorem child_sound {b x} (p : Proper b x) (beta right) :
    Proper b (child b beta right x) ∧ ∀ j < 15, ∀ h < 22, ∀ i < b.nx, ∀ k < b.nb,
      project j (child b beta right x) h i k = scalarChild b beta right (project j x) h i k := by
  constructor
  · intro h hh i hi k hk
    cases beta
    · exact (one p false right (u:=i) (t:=k) (j:=0) hh hk hi (by decide)).1
    · exact (one p true right (u:=k) (t:=i) (j:=0) hh hi hk (by decide)).1
  · intro j hj h hh i hi k hk
    cases beta
    · exact (one p false right (u:=i) (t:=k) hh hk hi hj).2
    · exact (one p true right (u:=k) (t:=i) hh hi hk hj).2
#print axioms child_sound
end Joint104.Literal.Parameter

-- ParameterWalk
namespace Joint104.Literal.Parameter
open Lanes
set_option maxHeartbeats 4000000

def Agrees (b : Box) (j : Nat) (x : Tensor) (z : Scalar) :=
  ∀ h < 22, ∀ i < b.nx, ∀ k < b.nb, project j x h i k = z h i k

theorem descend {b x z j} (p : Proper b x) (a : Agrees b j x z) (hj : j < 15)
    (beta right) : Agrees b j (child b beta right x) (scalarChild b beta right z) := by
  intro h hh i hi k hk
  rw [(child_sound p beta right).2 _ hj _ hh _ hi _ hk]
  have eq (t) (ht : t < across b beta) :
      strip b beta (project j x) h t = strip b beta z h t := by
    apply List.map_congr_left
    intro u hu
    rw [List.mem_range] at hu
    cases beta
    · exact a _ hh _ hu _ ht
    · exact a _ hh _ ht _ hu
  unfold scalarChild
  have ht : (if beta then i else k) < across b beta := by
    cases beta
    · exact hk
    · exact hi
  simp only [eq _ ht]

def atEnd (b : Box) (p n : Nat) (x : Tensor) (l : Leaf) :=
  b.id == l.box && l.panel == p && l.ordinal == n && l.layers.length == 22 &&
  (List.range 22).all fun h => (List.range b.nx).all fun i =>
    (List.range b.nb).all fun k => (List.range 15).all fun j =>
      decide (Cut.dominates (atLayer l.layers h) b (i*b.nb+k) j (value (x h i k) j))

def Terminal (b : Box) (p n j : Nat) (z : Scalar) (l : Leaf) :=
  b.id = l.box ∧ l.panel = p ∧ l.ordinal = n ∧ l.layers.length = 22 ∧
    ∀ h < 22, ∀ i < b.nx, ∀ k < b.nb,
      Cut.dominates (atLayer l.layers h) b (i*b.nb+k) j (z h i k)

theorem endpoint {b p n j x z l} (a : Agrees b j x z) (hj : j < 15)
    (e : atEnd b p n x l = true) : Terminal b p n j z l := by
  simp only [atEnd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨w,y⟩,u⟩,v⟩,t⟩ := e
  refine ⟨w,y,u,v,?_⟩
  intro h hh i hi k hk
  rw [←a _ hh _ hi _ hk]
  exact t _ hh _ hi _ hk _ hj

#print axioms endpoint
end Joint104.Literal.Parameter
