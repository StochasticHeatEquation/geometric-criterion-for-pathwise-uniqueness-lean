import L06PowerLiteSound

noncomputable section
namespace L18Link19.Direct.L06Young
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩
attribute [local irreducible] Power.power? Power.beta Fixed.add Fixed.neg Fixed.mul Fixed.divide Fixed.divInt Fixed.point
def youngR (i j : ℕ) : I := one / Power.beta j - point i
def finish (r t : I) : Power.Cut := do
  let v ← Power.power? (t/r) (r/(r-one))
  return some ((r-one)*v)
def guardedR (r t : I) : Power.Cut := do
  guard (0 < (r-one).lo ∧ 0 < r.lo)
  finish r t
def interior (i j : ℕ) (t : I) : Power.Cut := do
  guard (j*(1+i) < 1000 ∧ 0 < (Power.beta j).lo)
  guardedR (youngR i j) t
def tail (i j : ℕ) (t : I) : Power.Cut :=
  if j = 0 then some (some t)
  else if j*(1+i)=1000 then some (if t.hi ≤ S then some (point 0) else none)
  else interior i j t
def head (i j : ℕ) (t : I) : Power.Cut := do
  guard (0 < t.lo)
  tail i j t
theorem old_eq_head (i j : ℕ) (t : I) : Power.young i j t = head i j t := by
  delta Power.young head tail interior guardedR youngR finish
  rfl
theorem guard_then_some {A : Type} {P : Prop} [Decidable P] {f : Option A} {v : A}
    (h : (do guard P; f) = some v) : P ∧ f = some v := by
  by_cases hp : P
  · exact ⟨hp,by simpa [guard,hp] using h⟩
  · simp [guard,hp] at h
theorem finish_some {r t a : I} (h : finish r t = some (some a)) :
    ∃ v, Power.power? (divide t r) (divide r (add r (neg one))) = some v ∧
      mul (add r (neg one)) v = a := by
  change (Power.power? (divide t r) (divide r (add r (neg one)))).bind
    (fun v => some (some (mul (add r (neg one)) v))) = some (some a) at h
  obtain ⟨v,hv,hout⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v,hv,Option.some.inj (Option.some.inj hout)⟩
#print axioms old_eq_head
#print axioms guard_then_some
#print axioms finish_some
end L18Link19.Direct.L06Young
