import L18A20Ordinary
import Unified.Joint104.Matrix

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
set_option maxRecDepth 32768
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 1024


/- Part 2. No enumeration of archived matrices, no implicit canonicalization. -/
def extra (m : Joint104.Band) := m.rows.map asRow

theorem arity (m : Joint104.Band) :
    (L29Dual.matrix m.a m.b m.c m.d).length = m.arity := by
  have six : List.finRange 6 = [0,1,2,3,4,5] := by decide
  unfold L29Dual.matrix Joint104.Band.arity
  split_ifs <;> simp [six]

/-- Algebraic conversion of the exact rational numerator, with the two
    degenerate right-end cases kept separate. Only 6/13 syntactic cases. -/
theorem band_column (m : Joint104.Band) (hm : m.Valid) (j : ℕ)
    (y : Unified.Theory02.Row)
    (hy : (L29Dual.matrix m.a m.b m.c m.d)[j]? = some y) (i : Fin 19) :
    y i * (m.den j : ℝ) = (m.num j i.val : ℝ) := by
  have six : List.finRange 6 = [0,1,2,3,4,5] := by decide
  have lt := (List.getElem?_eq_some_iff.mp hy).choose
  rw [arity] at lt
  have hb : (m.b:ℝ) ≠ 0 := by exact_mod_cast hm.1.1.ne'
  by_cases hd : m.d = 0
  · by_cases ha : m.a = 0
    · simp [Joint104.Band.arity, hd, ha] at lt
    simp [Joint104.Band.arity, hd, ha] at lt
    interval_cases j <;>
      simp [L29Dual.matrix, hd, ha, six] at hy <;> subst y <;>
      fin_cases i <;>
      norm_num [L29Dual.low, L29Dual.vcol, L29Dual.rcol, Unified.Theory02.col,
        Joint104.Band.den, Joint104.Band.num, productColumn, unitAt, hd] <;>
      field_simp <;> ring
  · have hd' : (m.d:ℝ) ≠ 0 := by exact_mod_cast hd
    simp [Joint104.Band.arity, hd] at lt
    interval_cases j <;>
      simp [L29Dual.matrix, hd, six] at hy <;> subst y <;>
      fin_cases i <;>
      norm_num [L29Dual.low, L29Dual.high, L29Dual.sec, L29Dual.vcol, L29Dual.rcol,
        Unified.Theory02.col, Joint104.Band.den, Joint104.Band.num, productColumn,
        unitAt, hd] <;> field_simp <;> ring

def mkBand (m : Joint104.Band) (hm : m.Valid) : L29Dual.Band where
  a := m.a
  b := m.b
  c := m.c
  d := m.d
  extra := extra m
  hb := hm.1.1
  ord := by
    rcases hm.1.2.1 with ⟨d,c⟩ | ⟨d,h⟩
    · simp [d,c]
    · simp [d.ne',h]
  valid := by
    unfold L29Dual.MatrixPass
    apply pairwise_at
    · rw [extra, List.length_map, arity, hm.1.2.2]
    intro j x y hx hy
    rw [extra, List.getElem?_map] at hx
    cases hv : m.rows[j]? with
    | none => simp [hv] at hx
    | some v =>
      rw [hv, Option.map_some] at hx
      cases Option.some.inj hx
      obtain ⟨hd,s,hs,h⟩ := hm.2 j v hv
      exact compatible_of_scaled (num := fun i => m.num j i.val)
        hd hs h (band_column m hm j y hy)

#print axioms arity
#print axioms band_column
end L18Link19
end
