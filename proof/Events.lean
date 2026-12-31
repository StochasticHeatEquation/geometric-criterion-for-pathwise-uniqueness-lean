import ControlDot
open CertTree Unified.Theory06 Unified.Local19 CertApply
noncomputable section
namespace CertStream
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev Packet := Fin 22 → Fin 2 → Fin 2 → Fin 15 → ℤ
def tensor (p : Packet) : Tensor := fun k x y c =>
  if h : k < 22 ∧ x < 2 ∧ y < 2 ∧ c < 15 then
    p ⟨k,h.1⟩ ⟨x,h.2.1⟩ ⟨y,h.2.2.1⟩ ⟨c,h.2.2.2⟩ else 0

inductive Event (α : Type) where
  | split (d : Axis)
  | panel (p : Packet)
  | amp (a : α)

variable {α : Type}
abbrev TailTest (α : Type) := Tensor → List α → Prop
def corners (n m : ℕ) (T : Net) (p : Packet) :=
  ∀ k ≤ 21, ∀ c < 15, ∀ i ≤ n, ∀ j ≤ m,
    (n:ℤ)*m*T k c i j ≤
      ((n:ℤ)-i)*(((m:ℤ)-j)*tensor p k 0 0 c+j*tensor p k 0 1 c)+
      i*(((m:ℤ)-j)*tensor p k 1 0 c+j*tensor p k 1 1 c)

inductive Read (ok : TailTest α) (n m : ℕ) : Net → List (Event α) → Tree → Prop
  | terminal (T : Net) (p : Packet) (a : List α)
      (h : corners n m T p) (g : ok (tensor p) a) :
      Read ok n m T (.panel p :: a.map Event.amp) (.leaf (tensor p))
  | fork (T : Net) (d : Axis) (s t : List (Event α)) (l r : Tree)
      (hl : Read ok n m (child n m T d false) s l)
      (hr : Read ok n m (child n m T d true) t r) :
      Read ok n m T (.split d :: (s ++ t)) (.split d l r)

variable {ok : TailTest α} {n m : ℕ} {T : Net} {s : List (Event α)} {t : Tree}
theorem sound (h : Read ok n m T s t) : Pass n m T t := by
  induction h with
  | terminal T p a h g => exact h
  | fork T d s t l r hl hr il ir => exact ⟨il,ir⟩

theorem payload (h : Read ok n m T s t) {x y u w : ℝ} {A : Tensor}
    (l : AtLeaf t x y A u w) :
    ∃ p a before after, A = tensor p ∧ ok A a ∧
      s = before ++ (.panel p :: a.map Event.amp) ++ after := by
  induction h generalizing x y u w with
  | terminal T p a h g =>
    cases l
    exact ⟨p,a,[],[],rfl,g,by simp⟩
  | fork T d s t left right hl hr il ir =>
    cases l with
    | next _ b _ _ _ _ e =>
      cases b
      · obtain ⟨p,a,b,c,h,g,rfl⟩ := il e
        exact ⟨p,a,.split d :: b,c ++ t,h,g,by simp⟩
      · obtain ⟨p,a,b,c,h,g,rfl⟩ := ir e
        exact ⟨p,a,.split d :: (s ++ b),c,h,g,by simp⟩

open CertDot
inductive Trace : Cell → ℝ → Prop
  | input {a r x} (h : Unified.Theory07.Grid.inside a x) (w : a.hi-a.lo ≤ r) :
      Trace (start a r) x
  | minus {a b x y} (h : Trace a x) (g : Trace b y) : Trace (sub a b) (x-y)
  | stack {a x r} (h : Trace a x) (g : a.radius ≤ r) : Trace ⟨a.center,r⟩ x
  | dot {k : ℕ} {a b : Fin k → Cell} {x y : Fin k → ℝ} {A B e f : ℤ}
      (ha : ∀ i, Trace (a i) (x i)) (hb : ∀ i, Trace (b i) (y i))
      (hc : ∀ i, |(a i).center| ≤ A) (hd : ∀ i, |(b i).center| ≤ B)
      (he : ∀ i, (a i).radius ≤ e) (hf : ∀ i, (b i).radius ≤ f) :
      Trace (prod a b A B e f) (∑ i, x i*y i)

theorem verified {a x} (h : Trace a x) : Holds a x := by
  induction h with
  | input h g => exact start_mem h g
  | minus _ _ ih ig => exact sub_mem ih ig
  | stack _ g ih => exact widen ih g
  | dot _ _ c d e f ih ig => exact prod_mem ih ig c d e f

def Rounded (X Y : Panel) (M V : ℝ) (j : ℕ) (net : Net)
    (B : ℕ → ℕ → ℕ → ℝ) :=
  ∀ k ≤ 21, ∀ i ≤ X.n-1, ∀ l ≤ Y.n-1, ∃ a, Trace a (B k i l) ∧
    top a + adj X Y M + ⌈2^38*V⌉ + (if j = 0 then 1024 else 0) ≤ net k j i l

theorem upper {X Y M V j B} (h : Rounded X Y M V j T B) : Upper X Y M V j T B := by
  constructor
  intro k hk i hi l hl
  obtain ⟨a,g,w⟩ := h k hk i hi l hl
  have ht := top_mem (verified g)
  omega
#print axioms sound
#print axioms payload
#print axioms upper
end CertStream
