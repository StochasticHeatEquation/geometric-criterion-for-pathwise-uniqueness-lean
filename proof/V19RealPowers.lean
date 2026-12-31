import V19OpsFast

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 2600
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

theorem head_at {α : Type} {l : List α} {a : α}
    (h : l[0]? = some a) (d : α) : l.headD d = a := by
  cases l with
  | nil => simp at h
  | cons u us => exact Option.some.inj h

theorem zip_at {α β : Type} {l : List α} {m : List β} {a : α} {b : β}
    {i : ℕ} (h : l[i]? = some a) (g : m[i]? = some b) :
    (l.zip m)[i]? = some (a,b) := by
  obtain ⟨hl,el⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hm,em⟩ := List.getElem?_eq_some_iff.mp g
  rw [List.getElem?_eq_getElem (by rw [List.length_zip];exact lt_min hl hm),List.getElem_zip,el,em]

theorem power_any {x : I} {a : ℝ} (hx : Holds x a) (n : ℕ) :
    (Width.powerRow x n).length = n ∧
    ∀ i < n, ∃ z, (Width.powerRow x n)[i]? = some z ∧ Holds z (a^(n-1-i)) := by
  induction n with
  | zero => exact ⟨rfl,by intro i h;omega⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨rfl,?_⟩
      intro i h
      obtain rfl : i = 0 := by omega
      exact ⟨_,rfl,by simpa using Holds.one⟩
    | succ n =>
      rw [Width.powerRow]
      refine ⟨by dsimp only;rw [List.length_cons,ih.1],?_⟩
      intro i hi
      cases i with
      | zero =>
        obtain ⟨v,h,hv⟩ := ih.2 0 (by omega)
        have he : (Width.powerRow x (n+1)).headD Fixed.one = v := by
          exact head_at h _
        refine ⟨_,rfl,?_⟩
        rw [he]
        simpa [pow_succ] using hv.mul hx
      | succ i =>
        obtain ⟨z,h,hz⟩ := ih.2 i (by omega)
        refine ⟨z,h,?_⟩
        rw [show (n+1+1)-1-(i+1)=(n+1)-1-i by omega]
        exact hz

theorem products_any {x q : I} {a b : ℝ} (hx : Holds x a) (hq : Holds q b) (n : ℕ) :
    (productsFrom x q n).length = n ∧
    ∀ i < n, ∃ z, (productsFrom x q n)[i]? = some z ∧ Holds z (b*a^(n-1-i)) := by
  induction n with
  | zero => exact ⟨rfl,by intro i h;omega⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨rfl,?_⟩
      intro i h
      obtain rfl : i = 0 := by omega
      exact ⟨_,rfl,by simpa using hq⟩
    | succ n =>
      rw [productsFrom]
      refine ⟨by dsimp only;rw [List.length_cons,ih.1],?_⟩
      intro i hi
      cases i with
      | zero =>
        obtain ⟨v,h,hv⟩ := ih.2 0 (by omega)
        have he : (productsFrom x q (n+1)).headD q = v := by
          exact head_at h _
        refine ⟨_,rfl,?_⟩
        rw [he]
        simpa [pow_succ,mul_assoc] using hv.mul hx
      | succ i =>
        obtain ⟨z,h,hz⟩ := ih.2 i (by omega)
        refine ⟨z,h,?_⟩
        rw [show (n+1+1)-1-(i+1)=(n+1)-1-i by omega]
        exact hz

theorem choose_eq (k : Fin 20) : Width.choose k = Nat.choose 19 k := by
  have e (n : ℕ) : Width.fact n = Nat.factorial n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Width.fact,ih,Nat.factorial_succ]
  rw [Width.choose,e,e,e,Nat.choose_eq_factorial_div_factorial (by omega : k.val ≤ 19)]

#check List.getElem?_zipIdx
#check List.getElem?_reverse
#print axioms products_any
end V19Receipt
