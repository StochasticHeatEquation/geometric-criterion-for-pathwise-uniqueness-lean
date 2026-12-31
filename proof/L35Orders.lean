import Unified.Joint104.Orders
import Clipped
noncomputable section
namespace Old104Geometry
open CertDisc CertLiteral CertBoxes Unified.Local19 Unified.Theory06
namespace Hist
abbrev Input := Joint104.Literal.Local.Input
abbrev Box := Joint104.Literal.Box
end Hist
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def hwidth (r : Hist.Input) := 25*(min (3*r.y) 1224750 - max (3*r.x) 1000000)
def vwidth (r : Hist.Input) := r.hi-r.lo

private theorem test {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q) (k : ℕ) :
    ((a:ℝ)/b)*((p:ℝ)/q)^k ≤ 1/10^6 ↔ 10^6*a*p^k ≤ b*q^k := by
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, mul_comm _ ((10:ℝ)^6), ← mul_assoc]
  exact_mod_cast Iff.rfl

theorem least {a b p q n : ℕ} (hb : 0 < b) (hq : 0 < q)
    (h : Joint104.Literal.Local.least a b p q n) :
    IsLeast {k | Good ((a:ℝ)/b) ((p:ℝ)/q) k} n := by
  obtain ⟨lo,hi,ok,prior⟩ := h
  refine ⟨⟨lo,hi,(test hb hq n).mpr ok⟩, ?_⟩
  intro i h
  by_contra! bad
  exact (not_le.mpr (prior i (List.mem_range.mpr bad) h.1)) ((test hb hq i).mp h.2.2)

structure Fields (r : Hist.Input) (b : Box) : Prop where
  id : r.id = b.id
  left : r.x = b.left
  right : r.y = b.right
  lo : r.lo = b.lo
  hi : r.hi = b.hi

private theorem zipped {α β : Type} {a : α} {b : β} {l : List α} {t : List β} {k : ℕ}
    (ha : l[k]? = some a) (hb : t[k]? = some b) : (a,b) ∈ l.zip t := by
  induction l generalizing t k with
  | nil => simp at ha
  | cons x xs ih =>
    cases t with
    | nil => simp at hb
    | cons y ys =>
      cases k with
      | zero => simp at ha hb; subst a b; simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha hb
        exact List.mem_cons_of_mem _ (ih ha hb)

theorem validity {i : ℕ} {r : Hist.Input} {b : Hist.Box}
    (hr : Joint104.Literal.Local.inputs[i]? = some r)
    (hb : Joint104.Literal.boxes[i]? = some b) :
    Joint104.Literal.Local.valid r b :=
  Joint104.Literal.Local.local_orders.2.2 (r,b) (zipped hr hb)

def labels (r : Hist.Input) := (r.id,r.x,r.y,r.lo,r.hi)

private theorem raw_match (i : Fin 35) :
    (Joint104.Literal.Local.inputs[i.val]?).map labels =
      some ((box i).id,(box i).left,(box i).right,(box i).lo,(box i).hi) := by
  fin_cases i <;> rfl

theorem fields (i : Fin 35) {r : Hist.Input}
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r) : Fields r (box i) := by
  have h := raw_match i
  rw [hr] at h
  simp only [Option.map_some, Option.some.injEq, labels, Prod.mk.injEq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem cost {p : Panel} {k : ℕ} (h : Joint104.Literal.Local.root p.n k)
    (hp : 1 ≤ p.n) : p.cost = k := by
  obtain ⟨hk,lo,hi⟩ := h
  have e : (((2*p.n-1 : ℕ):ℝ)) = 2*p.n-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have e' : (((k-1 : ℕ):ℝ))+1 = k := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  have eq : ⌊Real.sqrt (2*(p.n:ℝ)-1)⌋₊ = k-1 := by
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_,?_⟩
    · apply Real.le_sqrt_of_sq_le
      rw [← e]; exact_mod_cast lo
    · rw [e',Real.sqrt_lt' (by positivity),← e];exact_mod_cast hi
  unfold Panel.cost Panel.factor
  rw [eq,add_comm,e']

#print axioms least
#print axioms validity
#print axioms fields
#print axioms cost
end Old104Geometry
end
