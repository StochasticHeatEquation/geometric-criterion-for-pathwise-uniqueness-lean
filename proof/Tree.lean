import OrdinaryControls
open Unified.Theory06 Finset
noncomputable section
namespace CertTree
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev Grid := ℕ → ℕ → ℤ
abbrev Net := ℕ → ℕ → Grid

def ev (n m : ℕ) (x y : ℝ) (g : Grid) :=
  curve n x (fun i => evalI m y (g i))

def total (n m : ℕ) (v x y : ℝ) (T : Net) (c : ℕ) :=
  curve 21 v (fun k => ev n m x y (T k c))

theorem transpose (n m : ℕ) (x y : ℝ) (g : Grid) :
    ev n m x y g = ev m n y x (fun i j => g j i) := by
  simp only [ev,evalI,binomial,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def part (upperHalf : Bool) (n : ℕ) (a : ℕ → ℤ) :=
  if upperHalf then upper n a else lower a

def embed (upperHalf : Bool) (u : ℝ) := if upperHalf then (1+u)/2 else u/2

theorem part_bound (b : Bool) (n : ℕ) {u : ℝ} (hu : UnitPt u) (a : ℕ → ℤ) :
    evalI n (embed b u) a ≤ evalI n u (part b n a) := by
  cases b
  · exact lower_bound n hu a
  · exact upper_bound n hu a

inductive Axis where
  | x | y

def child (n m : ℕ) (T : Net) (d : Axis) (b : Bool) : Net :=
  match d with
  | .x => fun k c i j => part b n (fun u => T k c u j) i
  | .y => fun k c i => part b m (T k c i)

def px : Axis → Bool → ℝ → ℝ
  | .x,b,u => embed b u
  | .y,_,u => u

def py : Axis → Bool → ℝ → ℝ
  | .x,_,u => u
  | .y,b,u => embed b u

theorem child_bound (n m : ℕ) (T : Net) (d : Axis) (b : Bool)
    {v x y : ℝ} (hv : UnitPt v) (hx : UnitPt x) (hy : UnitPt y) (c : ℕ) :
    total n m v (px d b x) (py d b y) T c ≤ total n m v x y (child n m T d b) c := by
  apply Unified.Theory06.mono hv
  intro k _
  cases d with
  | x =>
    rw [transpose,transpose n m x y]
    exact Unified.Theory06.mono hy fun j _ => part_bound b n hx (fun i => T k c i j)
  | y =>
    exact Unified.Theory06.mono hx fun i _ => part_bound b m hy (T k c i)

inductive Tree where
  | leaf (A : Tensor)
  | split (axis : Axis) (left right : Tree)

def Pass (n m : ℕ) : Net → Tree → Prop
  | T,.leaf A => ∀ k ≤ 21, ∀ c < 15, ∀ i ≤ n, ∀ j ≤ m,
      (n:ℤ)*m*T k c i j ≤
        ((n:ℤ)-i)*(((m:ℤ)-j)*A k 0 0 c+j*A k 0 1 c)+i*(((m:ℤ)-j)*A k 1 0 c+j*A k 1 1 c)
  | T,.split d l r => Pass n m (child n m T d false) l ∧ Pass n m (child n m T d true) r

inductive AtLeaf : Tree → ℝ → ℝ → Tensor → ℝ → ℝ → Prop
  | here (A : Tensor) {x y : ℝ} (hx : UnitPt x) (hy : UnitPt y) : AtLeaf (.leaf A) x y A x y
  | next (d : Axis) (b : Bool) (l r : Tree) {x y u w : ℝ} {A : Tensor}
      (hx : UnitPt x) (hy : UnitPt y) (h : AtLeaf (if b then r else l) x y A u w) :
      AtLeaf (.split d l r) (px d b x) (py d b y) A u w

theorem cover (t : Tree) {x y : ℝ} (hx : UnitPt x) (hy : UnitPt y) :
    ∃ A u w, AtLeaf t x y A u w := by
  induction t generalizing x y with
  | leaf A => exact ⟨A,x,y,.here A hx hy⟩
  | split d l r il ir =>
    cases d with
    | x =>
      rcases halves hx with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
      · obtain ⟨A,u,w,h⟩ := il hz hy
        exact ⟨A,u,w,.next .x false l r hz hy h⟩
      · obtain ⟨A,u,w,h⟩ := ir hz hy
        exact ⟨A,u,w,.next .x true l r hz hy h⟩
    | y =>
      rcases halves hy with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
      · obtain ⟨A,u,w,h⟩ := il hx hz
        exact ⟨A,u,w,.next .y false l r hx hz h⟩
      · obtain ⟨A,u,w,h⟩ := ir hx hz
        exact ⟨A,u,w,.next .y true l r hx hz h⟩

theorem all_leaves {t : Tree} {A : Tensor} {n m c : ℕ} {T : Net} {x y u w v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : c < 15) (hv : UnitPt v) (h : AtLeaf t x y A u w)
    (ok : Pass n m T t) :
    total n m v x y T c ≤ poly A v u w c := by
  induction h generalizing T with
  | here A hx hy =>
    apply Unified.Theory06.mono hv
    intro k hk
    refine rectangle hn hm hx hy (fun i j => (T k c i j:ℝ))
      (A k 0 0 c) (A k 0 1 c) (A k 1 0 c) (A k 1 1 c) ?_
    intro i hi j hj
    rw [Pass] at ok
    exact_mod_cast ok k hk c hc i hi j hj
  | next d b l r hx hy _ ih =>
    refine (child_bound n m T d b hv hx hy c).trans (ih ?_)
    rw [Pass] at ok
    cases b
    · exact ok.1
    · exact ok.2

theorem physical {t : Tree} {A : Tensor} {n m c : ℕ} {T : Net} {x y u w v P E : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : c < 15) (hv : UnitPt v) (h : AtLeaf t x y A u w)
    (ok : Pass n m T t) (I : ℝ) (err : |P-I| ≤ E)
    (guard : 2^38*(I+E)+(if c = 0 then 1024 else 0) ≤ total n m v x y T c) :
    P + (if c = 0 then 1/2^28 else 0) ≤ poly A v u w c / 2^38 := by
  have h1 := guard.trans (all_leaves hn hm hc hv h ok)
  split_ifs at h1 ⊢ <;> linarith only [h1,(abs_le.mp err).2]

#print axioms transpose
#print axioms part_bound
#print axioms child_bound
#print axioms cover
#print axioms all_leaves
#print axioms physical
end CertTree

