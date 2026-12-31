import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open scoped InnerProductSpace Real
namespace Unified.Theory02

structure Gram where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def Gram.q (M : Gram) (a b : ℝ) : ℝ :=
  M.xx*a^2 + 2*M.xy*a*b + M.yy*b^2

def mass : Gram := ⟨√π, √π / 2, 3 * √π / 4⟩
def derivGram : Gram := ⟨√π / 2, -√π / 4, 7 * √π / 8⟩
def kernel (l : ℝ) : Gram :=
  ⟨(l^2 * mass.xx + derivGram.xx)/(2*l),
   (l^2 * mass.xy + derivGram.xy)/(2*l),
   (l^2 * mass.yy + derivGram.yy)/(2*l)⟩

theorem mass_sq (a b : ℝ) :
    mass.q a b = √π * ((a+b/2)^2 + b^2/2) := by
  unfold Gram.q mass
  ring

theorem deriv_sq (a b : ℝ) :
    derivGram.q a b = √π * ((a-b/2)^2/2 + 3*b^2/4) := by
  unfold Gram.q derivGram
  ring

theorem kernel_q (l a b : ℝ) :
    (kernel l).q a b = (l^2 * mass.q a b + derivGram.q a b)/(2*l) := by
  simp only [Gram.q, kernel]
  ring

theorem both_psd {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    0 ≤ mass.q a b ∧ 0 ≤ (kernel l).q a b := by
  rw [kernel_q, mass_sq, deriv_sq]
  constructor <;> positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three independent entries of the Gram matrix of the two tests. -/
structure Entries (M : Gram) (g t : E) : Prop where
  xx : ⟪g,g⟫_ℝ = M.xx
  xy : ⟪g,t⟫_ℝ = M.xy
  yy : ⟪t,t⟫_ℝ = M.yy

theorem residual {M : Gram} {g t : E} (h : Entries M g t) (f : E) (a b : ℝ) :
    2*(a*⟪g,f⟫_ℝ + b*⟪t,f⟫_ℝ) - M.q a b - ‖f‖^2 =
      -‖(a • g + b • t) - f‖^2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (a • g + b • t)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm g t, h.xx, h.xy, h.yy, Gram.q]
  ring

theorem projection {M : Gram} {g t f : E} {G T H : ℝ}
    (h : Entries M g t) (hg : ⟪g,f⟫_ℝ = G) (ht : ⟪t,f⟫_ℝ = T)
    (hf : ‖f‖^2 = H) (a b : ℝ) :
    2*(a*G+b*T) - M.q a b - H ≤ 0 := by
  rw [← hg, ← ht, ← hf, residual h]
  exact neg_nonpos.mpr (sq_nonneg _)

#print axioms both_psd
#print axioms projection
end Unified.Theory02
