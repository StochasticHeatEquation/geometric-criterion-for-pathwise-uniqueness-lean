import V19Interpret
import Raw9

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open L29Dual (V matrix low high sec vcol rcol realRow Valid MatrixPass)
open Unified.Theory02 (evalRow evalCol halfLines)
open L29Rows (IntegerRow castRow)

/-- A support word is linked only through the nineteen used coordinates. -/
def word96 (w : ℕ) (r : IntegerRow) : Prop :=
  ∀ i : Fin 19, Packed.signed 96 w i = r i

def toRow (m : V) : Row := fun i => if h : i < 19 then m ⟨i,h⟩ else 0

theorem dot_toRow (m : V) (n : ℝ → ℝ) (β : ℝ) :
    dot (toRow m) (R7Support.vec n β) = evalRow m (actualY n β) := by
  rw [dot,← Fin.sum_univ_eq_sum_range]
  simp [evalRow,toRow,R7Support.vec]

theorem dot_word {r : IntegerRow} {w : ℕ} (word : word96 w r) (n : ℝ → ℝ) (β : ℝ) :
    dot (Packed.support w) (R7Support.vec n β) = evalRow (castRow r) (actualY n β) := by
  rw [← L29Dual.dot_real, dot, dot]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  change (Packed.signed 96 w j:ℝ) * _ = (L29Dual.extend r j:ℝ) * _
  rw [word ⟨j,h⟩, L29Dual.extend, dite_eq_left h]

/-- The six mass factors and their r-products use the same actual Y,
    including its identities at coordinates 2, 7 and 10. -/
private theorem factors (n : ℝ → ℝ) (β : ℝ) (i : Fin 6) :
    evalRow (vcol i) (actualY n β) ∈ Packed.factors (R7Support.vec n β) ∧
    evalRow (rcol i) (actualY n β) =
      R7Support.vec n β 1 * evalRow (vcol i) (actualY n β) := by
  let Y := actualY n β
  have h0 : Y 0 = 1 := rfl
  have h2 : Y 2 = Y 1 ^ 2 := rfl
  have h7 : Y 7 = Y 1 * Y 6 := rfl
  have h10 : Y 10 = Y 1 * Y 9 := rfl
  change evalRow (vcol i) Y ∈ ([1,Y 6,1-Y 6,Y 9,1-Y 9,Y 1] : List ℝ) ∧
    evalRow (rcol i) Y = Y 1 * evalRow (vcol i) Y
  fin_cases i <;>
    simp [vcol,rcol,evalRow,Pi.sub_apply,sub_mul,sum_sub_distrib,evalCol,h0,h2,h7,h10] <;>
    ring

theorem tier_exact (n : ℝ → ℝ) (β : ℝ) {a b c d : ℕ}
    {m : V} (hm : m ∈ matrix a b c d) :
    Packed.Exact (R7Support.vec n β) a b c d (dot (toRow m) (R7Support.vec n β)) := by
  rw [dot_toRow]
  have sub (u w : V) : evalRow (u-w) (actualY n β) =
      evalRow u (actualY n β)-evalRow w (actualY n β) := by
    simp only [evalRow,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have scale (s : ℝ) (i : Fin 6) : evalRow (s • vcol i) (actualY n β) =
      s * evalRow (vcol i) (actualY n β) := by
    simp only [evalRow,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  have lo (i : Fin 6) : Packed.Exact (R7Support.vec n β) a b c d
      (evalRow (low ((a:ℝ)/b) i) (actualY n β)) := by
    obtain ⟨hv,hr⟩ := factors n β i
    rw [low,sub,hr,scale]
    exact .low hv
  unfold matrix at hm
  by_cases hd : d = 0
  · simp only [ite_eq_left hd] at hm
    split at hm
    · simp at hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact lo i
  simp only [ite_eq_right hd,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨i,_,rfl|rfl⟩|rfl
  · exact lo i
  · obtain ⟨hv,hr⟩ := factors n β i
    rw [high,sub,hr,scale]
    exact .high hd hv
  · have e : evalRow (sec ((a:ℝ)/b) ((c:ℝ)/d)) (actualY n β) =
        R7Support.vec n β 2 - (((a:ℝ)/b+(c:ℝ)/d) * R7Support.vec n β 1 -
          (a:ℝ)/b * ((c:ℝ)/d)) := by
      have h0 : actualY n β 0 = 1 := rfl
      change _ = actualY n β 2 - (((a:ℝ)/b+(c:ℝ)/d) * actualY n β 1 -
          (a:ℝ)/b * ((c:ℝ)/d))
      simp only [sec,evalRow,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_add_distrib,
        sum_sub_distrib,evalCol,h0]
      ring
    rw [e]
    exact .secant hd

/-- Every projected 96-bit base or band word is a legacy Source.
    MatrixPass supplies one common positive scale, not nineteen scales. -/
theorem packed_source {n : ℝ → ℝ} {β : ℝ} {base extra : List IntegerRow}
    {a b c d w : ℕ} {r : IntegerRow} (word : word96 w r)
    (baseok : Valid n β base) (mtest : MatrixPass a b c d extra)
    (hr : r ∈ base ++ extra) :
    Packed.Source (R7Support.vec n β) a b c d w := by
  rcases List.mem_append.mp hr with hb|he
  · exact .base (by rw [dot_word word]; exact baseok r hb)
  obtain ⟨m,hm,hc⟩ := L29Dual.member mtest he
  obtain ⟨s,hs,upper⟩ := (halfLines _ _).mpr hc
  refine .tier (toRow m) s hs (tier_exact n β hm) ?_
  intro i hi
  change (Packed.signed 96 w i:ℝ) ≤ s * toRow m i
  rw [word ⟨i,hi⟩,toRow,dite_eq_left hi]
  exact upper ⟨i,hi⟩

#print axioms dot_toRow
#print axioms dot_word
#print axioms tier_exact
#print axioms packed_source
end V19Row
