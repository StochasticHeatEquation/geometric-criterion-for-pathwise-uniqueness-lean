import Unified.Theory02.Actual
import Unified.Theory02.PiBound

noncomputable section
open Real
namespace Unified.Theory02.Source

/-- Ordered hundredths from block four's reconstruction rule. -/
def pairs : List (ℤ × ℤ) :=
  [(30,20),(50,30),(70,30),(85,19),(94,10),(98,4),(40,52),(50,58),(70,45)]

def ell : ℝ := 119/100

def matrix (b : Bool) : Gram := if b then kernel ell else mass

def det (M : Gram) := M.xx*M.yy-M.xy^2

def adjA (M : Gram) (i j : ℤ) :=
  (M.yy*(i/100 : ℝ) - M.xy*(j/100 : ℝ))/det M

def adjB (M : Gram) (i j : ℤ) :=
  (M.xx*(j/100 : ℝ) - M.xy*(i/100 : ℝ))/det M

/-- Exact integer factors after removing the common factor √π. -/
structure Factors where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ

def factors (b : Bool) : Factors :=
  if b then ⟨153288,36644,154966,190400⟩ else ⟨4,2,3,4⟩

def denom (b : Bool) : ℤ :=
  let m := factors b
  100*(m.x*m.z-m.y^2)

def left (b : Bool) (i j : ℤ) :=
  let m := factors b
  m.d*(m.z*i-m.y*j)

def right (b : Bool) (i j : ℤ) :=
  let m := factors b
  m.d*(m.x*j-m.y*i)

theorem denom_pos (b : Bool) : 0 < denom b := by cases b <;> decide

theorem det_pos (b : Bool) : 0 < det (matrix b) := by
  have hp := Real.pi_pos
  cases b <;> norm_num [det, matrix, kernel, ell, mass, derivGram] <;>
    ring_nf <;> rw [Real.sq_sqrt hp.le] <;> linarith

theorem adjugate (b : Bool) (i j : ℤ) :
    adjA (matrix b) i j = (left b i j : ℝ) / ((denom b : ℝ)*√π) ∧
    adjB (matrix b) i j = (right b i j : ℝ) / ((denom b : ℝ)*√π) := by
  have hd := (det_pos b).ne'
  have he : (denom b : ℝ)*√π ≠ 0 :=
    (mul_pos (Int.cast_pos.mpr (denom_pos b)) (Real.sqrt_pos.2 Real.pi_pos)).ne'
  unfold adjA adjB
  rw [div_eq_div_iff hd he, div_eq_div_iff hd he]
  cases b <;> norm_num [det, matrix, kernel, ell, mass, derivGram, left, right, denom, factors]
    <;> constructor <;> ring

theorem quadratic (b : Bool) (i j : ℤ) :
    (matrix b).q (adjA (matrix b) i j) (adjB (matrix b) i j) =
      ((left b i j*i+right b i j*j : ℤ) : ℝ) / (((100*denom b : ℤ) : ℝ)*√π) := by
  rw [(adjugate b i j).1, (adjugate b i j).2]
  have hp := Real.sqrt_pos.2 Real.pi_pos
  cases b <;> norm_num [Gram.q, matrix, kernel, ell, mass, derivGram, left, right, denom, factors]
    <;> field_simp <;> ring

#print axioms det_pos
#print axioms adjugate
#print axioms quadratic
end Unified.Theory02.Source
