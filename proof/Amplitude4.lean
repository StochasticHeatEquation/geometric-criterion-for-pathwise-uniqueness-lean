import Certificate4
import Unified.Theory06.Legacy
open CertStream CertOrdered CertTree Unified.Theory06
noncomputable section
namespace CertAmp
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
abbrev Line := ℕ → ℤ
abbrev Idx := Fin 22 × Fin 2 × Fin 2
def greatest (A : Tensor) : Line := fun c =>
  Finset.univ.sup' Finset.univ_nonempty (fun i : Idx => A i.1 i.2.1 i.2.2 c)

def lifted (A : Tensor) : Tensor := fun k i j c =>
  Legacy.chord 21 (fun l => A l i j c) (21*k)
def lines (n : ℕ) (A : Tensor) :=
  (List.range (n+1)).flatMap fun k => [A k 0 0,A k 0 1,A k 1 0,A k 1 1]

inductive Token where
  | maximum | full | chord | split
  | test (rows : ℕ)
  | marker (coeff : Line)

def terminal (a : List Line) := Token.test a.length :: a.map Token.marker
theorem sizes (A : Tensor) : (lines 21 A).length = 88 ∧ (lines 1 A).length = 8 := by
  have he (n : ℕ) : ((List.range n).flatMap fun k =>
      [A k 0 0,A k 0 1,A k 1 0,A k 1 1]).length = n*4 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih];simp;omega
  unfold lines
  rw [he,he]
  decide

inductive Subtree (y : Row) : Tensor → List Token → Prop where
  | full {A} : Group y 21 A → Subtree y A (.full :: terminal (lines 21 A))
  | chord {A} : Group y 1 (lifted A) → Subtree y A (.chord :: terminal (lines 1 (lifted A)))
  | split {A l r} : Subtree y (halfLo A) l → Subtree y (halfHi A) r →
      Subtree y A (.split :: (l ++ r))
inductive Valid (y : Row) : Tensor → List Token → Prop where
  | maximum {A d} : (d = true ↔ 0 ≤ greatest A 4) →
      Tested y d (fun j => (greatest A j : ℝ)) →
      Valid y A (.maximum :: terminal [greatest A])
  | other {A a} : Subtree y A a → Valid y A a

theorem sub_sound {y A a} (h : Subtree y A a) : Amplitude y A := by
  induction h with
  | full h => exact .full h
  | @chord A h =>
    refine .chord ?_ h
    intro i _ j _ c _ k hk
    exact Legacy.chord_bound (fun l => A l i j c) (by decide : 0 < 21) hk
  | split _ _ l r => exact .bisect l r

theorem sound {y A a} (h : Valid y A a) : Amplitude y A := by
  cases h with
  | maximum e g =>
    refine .maximum (r := greatest A) ?_ e g
    intro k hk i hi j hj c _
    exact Finset.le_sup' (fun t : Idx => A t.1 t.2.1 t.2.2 c)
      (Finset.mem_univ (⟨k,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩))
  | other s => exact sub_sound s

def tails (y : Row) : Branch Token → Prop
  | .panel p a => Valid y (tensor p) a
  | .split _ l r => tails y l ∧ tails y r

theorem linked {y n m T} {b : Branch Token}
    (h : check n m T b) (g : tails y b) :
    Read (Valid y) n m T (events b) (tree b) := by
  induction b generalizing T with
  | panel p a => exact .terminal T p a h g
  | split d l r il ir =>
    rw [check] at h
    rw [tails] at g
    exact .fork T d _ _ _ _ (il h.1 g.1) (ir h.2 g.2)

theorem at_leaf {y n m T} {b : Branch Token} {x β u w A}
    (h : check n m T b) (g : tails y b) (l : AtLeaf (tree b) x β A u w) :
    Amplitude y A := by
  obtain ⟨_,_,_,_,_,ha,_⟩ := payload (linked h g) l
  exact sound ha
#print axioms sizes
#print axioms sound
#print axioms at_leaf
end CertAmp
