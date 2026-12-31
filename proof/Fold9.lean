import Exact9
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
namespace Initial9
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

variable {x y : ℝ}
def plus (a : Encl x) (b : Encl y) : Encl (x+y) := ⟨_,add_mem a.mem b.mem⟩
def minus (a : Encl x) (b : Encl y) : Encl (x-y) := ⟨_,sub_mem a.mem b.mem⟩
def mult (a : Encl x) (b : Encl y) : Encl (x*y) := ⟨_,mul_mem a.mem b.mem⟩
def opp (a : Encl x) : Encl (-x) := ⟨_,neg_mem a.mem⟩
def power (a : Encl x) (n : ℕ) : Encl (x^n) := ⟨_,CertOrdinary.naturalPower_mem a.mem n⟩
def safe (a : Encl x) := 0 < a.val.lo ∨ a.val.hi < 0
def ratio (a : Encl x) (b : Encl y) (h : safe b) : Encl (x/y) := by
  rw [div_eq_mul_inv]
  exact mult a (reciprocal b h)
def next (n : ℕ) {a : ℕ → ℝ} (l : Encl x) (h : Encl y) (v : ∀ i, Encl (a i))
    (i : ℕ) : Encl (step n x y a i) := by
  have z := plus (mult (mult (minus (plus (nn n) e1) (nn i)) l) (v i))
    (mult (mult (nn i) h) (v (i-1)))
  have r := divInt_mem z.mem (by omega : (0:ℤ) < (n:ℤ)+1)
  push_cast at r
  exact ⟨_,r⟩

def liftFold {ι : Type} {f : ι → ℝ × ℝ}
    (u : ∀ j, Encl (f j).1 × Encl (f j).2) (n : ℕ) {a : ℕ → ℝ}
    (v : ∀ i, Encl (a i)) (js : List ι) (i : ℕ) : Encl (CertConversion.fold f n a js i) :=
  match js with
  | [] => v i
  | j::tail => liftFold u (n+1) (next n (u j).1 (u j).2 v) tail i

def nd (X : Panel) (i : Fin X.n) : Encl (unit X i) := CertRoot.panelPoint e0 e1 i
def sep (X : Panel) := ∀ i j : Fin X.n, i ≠ j → safe (minus (nd X i) (nd X j))
def ends (X : Panel) (h : sep X) (i j : Fin X.n) :
    Encl (endpoints (unit X) i j).1 × Encl (endpoints (unit X) i j).2 := by
  by_cases he : i = j
  · subst j
    simp only [endpoints,sub_self,div_zero]
    exact ⟨e0,e0⟩
  exact ⟨ratio (opp (nd X j)) _ (h i j he),ratio (minus e1 (nd X j)) _ (h i j he)⟩
def col (X : Panel) (h : sep X) (i : Fin X.n) (k : ℕ) : Encl (column (unit X) i k) :=
  liftFold (f := endpoints (unit X) i) (ends X h i) 0 (a := fun _ => 1) (fun _ => e1) (other i) k
end Initial9
