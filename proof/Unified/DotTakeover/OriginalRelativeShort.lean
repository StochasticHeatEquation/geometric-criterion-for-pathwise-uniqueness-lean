import Unified.Hit27.HitLaplace27
noncomputable section
namespace Unified.DotTakeover.Occupation
open Unified.Laplace30

/-- Literal two-sided short-Laplace premise from occupation.tex and
sample-upper.tex: the actual terminal law, actual fixed indicator test,
every finite nonnegative base and increment, with the stated relative
error. No uniform continuous-test or compact support premise. -/
def OriginalRelativeShort (Q : Terminal) (f : ℝ → ℝ) (v a C e : ℝ) : Prop :=
  ∀ μ ν : State, 0 ≤ delta Q f μ ν ∧
    delta Q f μ ν ≤ value Q f μ * (C * v^(-a) * mass ν + e)

theorem OriginalRelativeShort.shortError {Q : Terminal} {f : ℝ→ℝ} {v a C e : ℝ}
    (h : OriginalRelativeShort Q f v a C e) : Unified.Hit27.ShortError Q f v a C e :=
  fun μ ν => (h μ ν).2

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.OriginalRelativeShort.shortError
