import WeightMatrix
open Finset CertOrdinary Unified.Theory07.Grid
noncomputable section
namespace CertDot
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 512
def S : ℝ := 2^224
theorem pos : 0 < S := by unfold S; positivity

structure Cell where
  center : ℤ
  radius : ℤ

def Holds (a : Cell) (x : ℝ) := |S*x-a.center| ≤ a.radius

def start (a : Interval) (r : ℤ) : Cell := ⟨a.lo,r⟩
theorem start_mem {a : Interval} {r : ℤ} {x : ℝ} (hx : inside a x)
    (hr : a.hi-a.lo ≤ r) : Holds (start a r) x := by
  have h := Fixed.scaled.mp hx
  have e : (a.hi:ℝ)-a.lo ≤ r := by exact_mod_cast hr
  unfold Holds S start
  unfold Fixed.S at h
  push_cast at h
  dsimp
  rw [abs_le]; constructor <;> nlinarith

def sub (a b : Cell) : Cell := ⟨a.center-b.center,a.radius+b.radius⟩
theorem sub_mem {a b : Cell} {x y : ℝ} (h : Holds a x) (g : Holds b y) :
    Holds (sub a b) (x-y) := by
  unfold Holds sub at *
  push_cast
  rw [show S*(x-y)-((a.center:ℝ)-b.center) = S*x-a.center-(S*y-b.center) by ring]
  exact (abs_sub _ _).trans (add_le_add h g)
theorem widen {a : Cell} {x : ℝ} {r : ℤ} (h : Holds a x) (hr : a.radius ≤ r) :
    Holds ⟨a.center,r⟩ x := h.trans (by exact_mod_cast hr : (a.radius:ℝ) ≤ r)

variable {n : ℕ}
def center (a b : Fin n → Cell) : ℤ := ∑ i, (a i).center * (b i).center
def cost (n : ℕ) (A B e f : ℤ) : ℤ := n*(e*B+A*f+e*f)
def prod (a b : Fin n → Cell) (A B e f : ℤ) : Cell :=
  ⟨⌊(center a b:ℝ)/S⌋,⌈(cost n A B e f:ℝ)/S⌉+1⟩

theorem prod_mem {x y : Fin n → ℝ} {a b : Fin n → Cell} {A B e f : ℤ}
    (ha : ∀ i, Holds (a i) (x i)) (hb : ∀ i, Holds (b i) (y i))
    (hc : ∀ i, |(a i).center| ≤ A) (hd : ∀ i, |(b i).center| ≤ B)
    (he : ∀ i, (a i).radius ≤ e) (hf : ∀ i, (b i).radius ≤ f) :
    Holds (prod a b A B e f) (∑ i, x i*y i) := by
  have h := dot_charge (fun i => S*x i) (fun i => S*y i)
    (fun i => ((a i).center:ℝ)) (fun i => ((b i).center:ℝ))
    (A := (A:ℝ)) (B := (B:ℝ)) (e := (e:ℝ)) (f := (f:ℝ))
    (δ := 0) (z := (center a b:ℝ))
    (fun i => by exact_mod_cast hc i) (fun i => by exact_mod_cast hd i)
    (fun i => (ha i).trans (by exact_mod_cast he i))
    (fun i => (hb i).trans (by exact_mod_cast hf i))
    (by simp [center])
  have g : |S*(∑ i, x i*y i)-(center a b:ℝ)/S| ≤ (cost n A B e f:ℝ)/S := by
    rw [le_div_iff₀ pos]
    have heq : (S*(∑ i, x i*y i)-(center a b:ℝ)/S)*S =
        ∑ i, S*x i*(S*y i) - (center a b:ℝ) := by
      rw [sub_mul,div_mul_cancel₀ _ pos.ne',mul_sum,sum_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have eq (z : ℝ) : |z| * S = |z*S| := by rw [abs_mul,abs_of_pos pos]
    rw [eq,heq]
    simpa [cost] using h
  unfold Holds prod
  dsimp
  push_cast
  have hl := Int.floor_le ((center a b:ℝ)/S)
  have hu := Int.lt_floor_add_one ((center a b:ℝ)/S)
  have hr := Int.le_ceil ((cost n A B e f:ℝ)/S)
  rw [abs_le] at g ⊢
  constructor <;> linarith

def top (a : Cell) : ℤ := ⌈2^38*(((a.center:ℝ)+a.radius)/S)⌉
theorem top_mem {a : Cell} {x : ℝ} (h : Holds a x) : ⌈2^38*x⌉ ≤ top a := by
  apply Int.ceil_le_ceil
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ pos,mul_comm]
  linarith [(abs_le.mp h).2]
#print axioms prod_mem
#print axioms top_mem
end CertDot
