import Unified.Joint104.Bernstein

namespace Joint104.Bernstein

/-- Put the factors 1/i, 1 ≤ i ≤ 19, over one denominator. -/
def lcm19 : Nat := 232792560
theorem clears : 0 < lcm19 ∧ ∀ i ∈ List.range' 1 19, 0 < i ∧ lcm19/i*i = lcm19 :=
  by decide +kernel

def errorDen : Nat := factor * 2^60 * lcm19

/-- Numerator of 2^38 eⱼ with the common denominator errorDen.
The entries in polys are A, D A, J, in blocks of lengths 9, 9, 8. -/
def coordinateError (ps : List Poly) (j : Nat) : Nat :=
  let b := ps[if j < 9 then j else j+9]?.getD []
  let dif := fun i => (get b (i+1) - get b i).natAbs
  let m := (List.range 19).foldl (fun k i => max k (dif i)) 0
  let a := 19*lcm19*(2^30*dif 0+38*m)
  if j < 9 then
    let db := ps[j+9]?.getD []
    let d := (List.range' 1 19).foldl
      (fun k i => max k ((get db i).natAbs*(lcm19/i))) 0
    a + 6*2^30*19*d
  else a

def extra (ps : List Poly) : List Int :=
  let e := coordinateError ps
  let amounts : List Nat :=
    [2*e 0+e 5+e 1+e 2,e 9+e 10+e 11+3*e 12,e 1+e 2,e 1+e 2+e 6,3*e 3,
      4*e 3+e 7,3*e 12+3*e 13+e 14,5*e 12+4*e 13,3*e 4+e 8,2*e 15+e 16,
      e 4,2*e 15,e 3,e 0,e 0+e 4]
  amounts.map fun x => Int.ofNat ((x+errorDen-1)/errorDen)

def chargeAtZero (r : Row) : Option (List Int) := (polys r.weights).map extra

theorem fromData {r es} (h : chargeAtZero r = some es) :
    ∃ ps, polys r.weights = some ps ∧ extra ps = es := by
  cases e : polys r.weights with
  | none => simp [chargeAtZero,e] at h
  | some ps => exact ⟨ps,rfl,by simpa [chargeAtZero,e] using h⟩

#print axioms clears
#print axioms fromData
end Joint104.Bernstein
