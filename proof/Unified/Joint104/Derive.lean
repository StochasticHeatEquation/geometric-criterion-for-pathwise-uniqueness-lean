import Unified.Joint104.FixedPool
import Unified.Joint104.Scale

namespace Joint104.Base
open Theory01.Panel49 Literal Literal.Selection

def spec (x : ChoiceWords) : Spec :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩

def Applies (s : Spec) := s.family = -1 ∧ s.choice < 888

def endpoint (s : Spec) (j : Nat) :=
  if s.choice < 767 then Pool.lower s j else Entropy.lower s j

def fast (s : Spec) (j : Nat) :=
  if s.choice < 767 then
    if Forms.casesOf s then Forms.lower s.choice j
    else if Supplement.includeRow s then Supplement.lower s.choice j
    else if Heat.includeRow s then Heat.cached s.choice j
    else Arc.lower s.choice j
  else Entropy.cached s j

theorem fast_eq : fast = endpoint := by
  unfold fast endpoint Pool.lower
  rw [Heat.cached_eq,Entropy.cached_eq]

def agreeing (s : Spec) (z : Line) : Bool :=
  if s.family = -1 ∧ s.choice < 888 then
    (List.finRange 19).all fun i => z.lower i == fast s i.val
  else true

def scan (p : Spec → Line → Bool) : List ChoiceWords → List Line → Bool
  | [], [] => true
  | c::cs, z::zs => p (spec c) z && scan p cs zs
  | _, _ => false

theorem mergeScan {p cs zs ds ws}
    (h : scan p cs zs = true) (k : scan p ds ws = true) :
    scan p (cs ++ ds) (zs ++ ws) = true := by
  induction cs generalizing zs with
  | nil => cases zs <;> first | contradiction | exact k
  | cons c cs ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      simp only [scan,Bool.and_eq_true] at h
      simp only [List.cons_append,scan,h.1,ih h.2,Bool.and_true]

theorem atScan {p cs zs} (h : scan p cs zs = true) {i : Nat} {c z}
    (a : cs[i]? = some c) (b : zs[i]? = some z) : p (spec c) z = true := by
  induction cs generalizing zs i with
  | nil => simp at a
  | cons x xs ih =>
    cases zs with
    | nil => simp at b
    | cons y ys =>
      simp only [scan,Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at a b
        subst x y
        exact h.1
      | succ i =>
        simp only [List.getElem?_cons_succ] at a b
        exact ih h.2 a b

theorem derived {c z} (ok : agreeing c z = true) (hc : Applies c) :
    ∀ i : Fin 19, z.lower i = endpoint c i.val := by
  unfold Applies at hc
  simp only [agreeing,if_pos hc,List.all_eq_true,beq_iff_eq,fast_eq] at ok
  exact fun i => ok i (List.mem_finRange i)

#print axioms derived
end Joint104.Base
