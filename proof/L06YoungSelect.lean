import L06YoungDefs
noncomputable section
namespace L18Link19.Direct.L06Young
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
attribute [local irreducible] Power.young Power.power? Power.beta Fixed.add Fixed.neg Fixed.mul Fixed.divide Fixed.divInt Fixed.point
theorem head_some {i j : ℕ} {t a : I} (h : Power.young i j t = some (some a)) :
    0<t.lo ∧ tail i j t = some (some a) := by
  rw [old_eq_head] at h
  exact guard_then_some h
theorem tail_zero {i j : ℕ} {t a : I} (hj : j=0) (h : tail i j t = some (some a)) : t=a := by
  rw [tail,if_pos hj] at h
  exact Option.some.inj (Option.some.inj h)
theorem tail_singular {i j : ℕ} {t a : I} (hj : j≠0) (hs : j*(1+i)=1000)
    (h : tail i j t = some (some a)) : t.hi≤S ∧ point 0=a := by
  rw [tail,if_neg hj,if_pos hs] at h
  have he := Option.some.inj h
  by_cases hc : t.hi≤S
  · rw [if_pos hc] at he
    exact ⟨hc,Option.some.inj he⟩
  · rw [if_neg hc] at he
    contradiction
theorem tail_interior {i j : ℕ} {t a : I} (hj : j≠0) (hs : j*(1+i)≠1000)
    (h : tail i j t = some (some a)) :
    j*(1+i)<1000 ∧ 0<(Power.beta j).lo ∧
        0<(add (youngR i j) (neg one)).lo ∧ 0<(youngR i j).lo ∧
        ∃ v, Power.power? (divide t (youngR i j)) (divide (youngR i j) (add (youngR i j) (neg one))) = some v ∧
          mul (add (youngR i j) (neg one)) v = a := by
  rw [tail,if_neg hj,if_neg hs] at h
  have hpair : (j*(1+i)<1000 ∧ 0<(Power.beta j).lo) ∧ guardedR (youngR i j) t = some (some a) :=
    guard_then_some h
  have hr : (0<(add (youngR i j) (neg one)).lo ∧ 0<(youngR i j).lo) ∧
      finish (youngR i j) t = some (some a) := guard_then_some hpair.2
  exact ⟨hpair.1.1,hpair.1.2,hr.1.1,hr.1.2,finish_some hr.2⟩
theorem young_selection {i j : ℕ} {t a : I} (ha : Power.young i j t = some (some a)) :
    0<t.lo ∧
    ((j=0 ∧ t=a) ∨
      (j≠0 ∧ j*(1+i)=1000 ∧ t.hi≤S ∧ point 0=a) ∨
      (j≠0 ∧ j*(1+i)<1000 ∧ 0<(Power.beta j).lo ∧
        0<(add (youngR i j) (neg one)).lo ∧ 0<(youngR i j).lo ∧
        ∃ v, Power.power? (divide t (youngR i j)) (divide (youngR i j) (add (youngR i j) (neg one))) = some v ∧
          mul (add (youngR i j) (neg one)) v = a)) := by
  have h := head_some ha
  refine ⟨h.1,?_⟩
  by_cases hj : j=0
  · exact Or.inl ⟨hj,tail_zero hj h.2⟩
  · by_cases hs : j*(1+i)=1000
    · exact Or.inr (Or.inl ⟨hj,hs,tail_singular hj hs h.2⟩)
    · exact Or.inr (Or.inr ⟨hj,tail_interior hj hs h.2⟩)
#print axioms young_selection
end L18Link19.Direct.L06Young
