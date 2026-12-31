import Unified.R7.ExactRows
import Unified.Joint104.Catalogue

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1024

def HasRow (q p : ℝ) (f : ℕ → ℤ) : Prop :=
  ∃ (a : Row) (F : Row → ℝ), Rule q p F ∧
    (∀ Y, evalRow a Y = F Y) ∧ ∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ a j

theorem by_expand {q p : ℝ} {f : ℕ → ℤ} {F : Row → ℝ}
    (rule : Rule q p F) (bounds : ∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ F (unit j)) :
    HasRow q p f := ⟨expand F,F,rule,expand_exact rule,bounds⟩

theorem scaled_bit (j : Fin 19) (k : ℕ) (hk : k < 19) :
    ((if j.val = k then S else 0 : ℤ):ℝ)/2^224 = unit j ⟨k,hk⟩ := by
  simp only [unit,Fin.ext_iff,apply_ite ((↑) : ℤ → ℝ), S, Int.cast_pow,
    Int.cast_ofNat,Int.cast_zero]
  split <;> norm_num

theorem scaled_quarter (j : Fin 19) :
    (((if j.val = 0 then S else 0 : ℤ)/4:ℤ):ℝ)/2^224 = unit j 0/4 := by
  by_cases hj : j.val = 0
  · have h : j = 0 := Fin.ext hj
    subst j
    norm_num [S,unit]
  · have h : j ≠ 0 := fun e => hj (congrArg Fin.val e)
    simp [hj,unit,h]

theorem upper_bit (j k : Fin 19) (v : ℤ) (x : ℝ) (h : x ≤ (v:ℝ)/2^224) :
    x * unit j k ≤ ((if j.val = k.val then v else 0 : ℤ):ℝ)/2^224 := by
  by_cases h' : j = k
  · subst j;simpa [unit] using h
  · simp [unit,h',show j.val ≠ k.val from fun e => h' (Fin.ext e)]

theorem negative_choice (q p : ℝ) (k : ℕ) (hk : k < 18) :
    HasRow q p (coefficient k) := by
  apply by_expand (Rule.neg ⟨k+1,by omega⟩)
  intro j
  have u : coefficient k j.val = -(if j.val = k+1 then S else 0) := by
    interval_cases k <;> rfl
  rw [u,Int.cast_neg,neg_div,scaled_bit j _ (by omega)]

#print axioms by_expand
#print axioms scaled_bit
#print axioms scaled_quarter
#print axioms upper_bit
#print axioms negative_choice
end L18Link19.Direct
end
