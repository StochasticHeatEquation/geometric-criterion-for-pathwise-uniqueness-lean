import Unified.Theory03.Operands

namespace Unified.Theory03.Fixed
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- Exactly the choice filter of Heat.includeRow after restricting to family -1. -/
def selected (k : ℕ) : Prop :=
  (34 ≤ k ∧ k < 94 ∧ (k-34)%5 < 3) ∨
  (94 ≤ k ∧ k < 142 ∧ (k-94)%3 = 2) ∨ (550 ≤ k ∧ k < 564)

def realValues (k : ℕ) : List (ℕ × ℝ) :=
  if k < 94 then
    let x := gridX ((k-34)/5)
    match (k-34)%5 with
    | 0 => [(14,1),(0,-x),(6,1+Real.log x)]
    | 1 => [(11,1),(0,-(2*x)),(9,2*(1+Real.log x))]
    | _ => [(0,2*(1-Real.log x)),(9,-(2*(1/x))),(3,-1),(4,-1)]
  else if k < 142 then
    let z := geomX ((k-94)/3)
    let lam := z*z/(Real.exp z-1-z)
    let s := Real.exp (-z)*(lam-1+z)
    [(0,lam),(9,-lam),(3,-(s/2)),(4,-(s/2)),(11,-(1/2))]
  else
    let h := gridX (k-550+12)
    if k < 557 then
      let a := -Real.log h/(1-h)
      let b := (1-h+h*Real.log h)/(h*(1-h)^2)
      let c := a+b*h
      [(0,c),(9,-c),(16,-b),(3,-(1/2)),(4,-(1/2))]
    else [(16,1),(9,-(1-h*(1-Real.log h))),(11,-(h/2))]

def Linked (xs : List (ℕ × I)) (ys : List (ℕ × ℝ)) : Prop :=
  ∀ j, Holds ((xs.lookup j).getD (point 0)) ((ys.lookup j).getD 0)

theorem empty_link : Linked [] [] := by
  intro j
  simpa using of_point 0

theorem link {a : I} {x : ℝ} {xs ys} {k : ℕ} (h : Holds a x) (t : Linked xs ys) :
    Linked ((k,a)::xs) ((k,x)::ys) := by
  intro j
  rw [List.lookup_cons, List.lookup_cons]
  cases j == k
  · exact t j
  · exact h

theorem values_link (k : ℕ) (hk : selected k) :
    Linked (values cacheLogs cacheExps cacheNegExps k) (realValues k) := by
  unfold selected at hk
  unfold values realValues
  by_cases ha : k < 94
  · let i := (k-34)/5
    have hi : i < 26 := by unfold i; omega
    have x := arg_holds i hi
    have y := logRead i hi
    have hx := (argGuards i hi).1
    rw [ite_eq_left ha, ite_eq_left ha]
    dsimp only
    have hcases : (k-34)%5 = 0 ∨ (k-34)%5 = 1 ∨ (k-34)%5 = 2 := by omega
    rcases hcases with h|h|h <;> rw [h]
    · exact link holds_one (link (of_neg x) (link (of_add holds_one y) empty_link))
    · exact link holds_one (link (of_neg (of_mul holds_two x))
        (link (of_mul holds_two (of_add holds_one y)) empty_link))
    · exact link (of_mul holds_two (of_sub holds_one y))
        (link (of_neg (of_mul holds_two (of_divide holds_one x hx)))
          (link (of_neg holds_one) (link (of_neg holds_one) empty_link)))
  rw [ite_eq_right ha, ite_eq_right ha]
  by_cases hb : k < 142
  · let i := (k-94)/3
    have hi : i < 16 := by unfold i; omega
    have z := geom_holds i hi
    obtain ⟨_,_,ep,en⟩ := geomRead i hi
    have lam := of_divide (of_mul z z) (of_sub (of_sub ep holds_one) z) (moment_pos i hi)
    have hs := of_neg (half (of_mul en (of_add (of_sub lam holds_one) z)))
    rw [ite_eq_left hb, ite_eq_left hb]
    exact link lam (link (of_neg lam) (link hs (link hs
      (link (of_neg (half holds_one)) empty_link))))
  rw [ite_eq_right hb, ite_eq_right hb]
  let i := k-550+12
  have hi : i < 26 := by unfold i; omega
  have h := arg_holds i hi
  have y := logRead i hi
  obtain ⟨_,hp,hq⟩ := argGuards i hi
  dsimp only
  by_cases hc : k < 557
  · rw [ite_eq_left hc, ite_eq_left hc]
    have d := of_sub holds_one h
    have a := of_divide (of_neg y) d hp
    have sqd : Holds (square (add one (neg (arg i)))) ((1-gridX i)^2) := by
      rw [sq]; exact of_mul d d
    have b := of_divide (of_add d (of_mul h y)) (of_mul h sqd) hq
    have c := of_add a (of_mul b h)
    have r := of_neg (half holds_one)
    exact link c (link (of_neg c) (link (of_neg b) (link r (link r empty_link))))
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact link holds_one (link (of_neg (of_sub holds_one (of_mul h (of_sub holds_one y))))
      (link (of_neg (half h)) empty_link))

def coefficient (k j : ℕ) := ((realValues k).lookup j).getD 0
def slotValue (k j : ℕ) :=
  ((values cacheLogs cacheExps cacheNegExps k).lookup j).getD (point 0)

theorem directed_error (k j : ℕ) (hk : selected k) :
    0 ≤ coefficient k j - (lower k j : ℝ)/S ∧
    coefficient k j - (lower k j : ℝ)/S ≤
      (((slotValue k j).hi:ℝ) - (slotValue k j).lo)/S := by
  have h : Holds (slotValue k j) (coefficient k j) := values_link k hk j
  rw [← cached_eq]
  change 0 ≤ coefficient k j - ((slotValue k j).lo:ℝ)/S ∧
    coefficient k j - ((slotValue k j).lo:ℝ)/S ≤ _
  rw [sub_div]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ scale_pos).mpr h.1),
    sub_le_sub ((le_div_iff₀ scale_pos).mpr h.2) le_rfl⟩

#print axioms empty_link
#print axioms link
#print axioms values_link
#print axioms directed_error
end
end Unified.Theory03.Fixed
