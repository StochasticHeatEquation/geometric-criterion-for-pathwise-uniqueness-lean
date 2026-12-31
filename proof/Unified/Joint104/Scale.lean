import Unified.Theory01.Table

namespace Joint104.Base
open Theory01 Theory01.Panel49

/-- Dot Rows0 through Rows24. Both offset-binary words are kept so that
later residual computations can read exactly the same base. -/
structure Line where
  box : Nat
  index : Nat
  exponent : Nat
  coefficients : Nat
  lowers : Nat

def signed (width word col : Nat) : Int :=
  Int.ofNat ((word >>> (width*col)) % 2^width) - Int.ofNat (2^(width-1))

def Line.value (z : Line) (i : Fin 19) := signed 96 z.coefficients i.val
def Line.lower (z : Line) (i : Fin 19) := signed 320 z.lowers i.val

def Column (v : Row) (z : Line) (i : Fin 19) :=
  v[i] = z.value i ∧ v[i] * 2^224 ≤ z.lower i * 2^z.exponent ∧
  z.lower i * 2^z.exponent < (v[i]+1)*2^224

instance (v z i) : Decidable (Column v z i) := by unfold Column; infer_instance

def Same (c : ChoiceWords) (v : Row) (z : Line) :=
  z.box = c.1 ∧ z.index = c.2.1 ∧ (z.exponent : Int) = 42 - c.2.2.2.2.1 ∧
  (0 : Int) < 2^z.exponent ∧ ∀ i : Fin 19, Column v z i

def check (c : ChoiceWords) (s : String) (z : Line) :=
  match decodeRow s with
  | none => false
  | some v =>
    decide (z.box = c.1 ∧ z.index = c.2.1 ∧ (z.exponent : Int) = 42 - c.2.2.2.2.1 ∧
      (0 : Int) < 2^z.exponent) && (List.finRange 19).all fun i => decide (Column v z i)

def test : List ChoiceWords → List String → List Line → Bool
  | [], [], [] => true
  | c::cs, s::ss, z::zs => check c s z && test cs ss zs
  | _,_,_ => false

theorem concat {cs ss zs ds ts ws}
    (h : test cs ss zs = true) (k : test ds ts ws = true) :
    test (cs ++ ds) (ss ++ ts) (zs ++ ws) = true := by
  induction cs generalizing ss zs with
  | nil =>
    cases ss <;> cases zs <;> first | contradiction | exact k
  | cons c cs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        simp only [test,Bool.and_eq_true] at h
        simp only [List.cons_append,test,h.1,ih h.2,Bool.and_true]

theorem lookup {cs ss zs} (h : test cs ss zs = true) {i : Nat} {c s v}
    (a : cs[i]? = some c) (b : ss[i]? = some s) (d : decodeRow s = some v) :
    ∃ z, zs[i]? = some z ∧ Same c v z := by
  induction cs generalizing ss zs i with
  | nil => simp at a
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons y ys =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        simp only [test,Bool.and_eq_true] at h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at a b
          subst x y
          have q := h.1
          simp only [check,d,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
          exact ⟨z,rfl,q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2,fun i => q.2 i (List.mem_finRange i)⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at a b ⊢
          exact ih h.2 a b

#print axioms concat
#print axioms lookup
end Joint104.Base
