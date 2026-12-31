import G04TangentSelect

noncomputable section
namespace L18Link19.Direct.TangentProof
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open SHEUnified.Group24 Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 12000
set_option maxHeartbeats 250000
attribute [local irreducible] Joint104.Literal.Fixed.mul Joint104.Literal.Fixed.divInt Joint104.Literal.Fixed.divide Joint104.Literal.Fixed.add Joint104.Literal.Fixed.neg Joint104.Literal.Fixed.point Joint104.Literal.Fixed.one Joint104.Shift.rat Joint104.Literal.Entropy.upper
set_option exponentiation.threshold 1024

def coefficientRow (g : Angular.Family) (e e' s C : ℝ) : Row := fun j =>
  let lam := (g.lam:ℝ)/g.q
  match j.val with
  | 0 => 1-max e e'-C
  | 1 => -s
  | 3 => -lam
  | 4 => -(lam*(1-(g.b:ℝ)/g.q))
  | 9 => (g.a:ℝ)/g.q
  | 11 => (g.b0:ℝ)/g.q
  | 12 => -(s*((g.w:ℝ)/g.q))
  | _ => 0

theorem column_mem {g : Angular.Family} {x y : Shift.Bound} {p : I × I} {s C : ℝ}
    (hq : 0 < g.q) (hx : 0 < x.q) (hy : 0 < y.q) (hs : Mem p.1 s) (hC : Mem p.2 C)
    (j : Fin 19) :
    Mem (Shift.column g x y p j.val) (coefficientRow g ((x.e:ℝ)/x.q) ((y.e:ℝ)/y.q) s C j) := by
  have hl := rat_mem (a:=g.lam) hq
  have hb := rat_mem (a:=g.b) hq
  have ha := rat_mem (a:=g.a) hq
  have hB := rat_mem (a:=g.b0) hq
  have hw := rat_mem (a:=g.w) hq
  have hE := max_mem (boundE_mem hx) (boundE_mem hy)
  obtain ⟨j,hj⟩ := j
  have h0 : Mem (point 0) 0 := by simpa only [Int.cast_zero] using point_ok 0
  interval_cases j
  · exact (one_ok.sub hE).sub hC
  · exact hs.neg
  · exact h0
  · exact hl.neg
  · exact (hl.mul (one_ok.sub hb)).neg
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact ha
  · exact h0
  · exact hB
  · exact (hs.mul hw).neg
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0

theorem exact_row (g : Angular.Family) (e e' s C : ℝ) (Y : Row) :
    evalRow (coefficientRow g e e' s C) Y =
      (1-max e e')*Y 0-((g.lam:ℝ)/g.q)*(Y 3+Y 4-((g.b:ℝ)/g.q)*Y 4)+
      ((g.a:ℝ)/g.q)*Y 9+((g.b0:ℝ)/g.q)*Y 11-s*(Y 1+((g.w:ℝ)/g.q)*Y 12)-C*Y 0 := by
  simp [evalRow,Fin.sum_univ_succ,coefficientRow]
  ring

#print axioms column_mem
#print axioms exact_row
end L18Link19.Direct.TangentProof
end
