import Unified.DotTakeover.G04Laplace.G04GeneralRateR4
open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual

theorem loss_identity_at (b : Branch) {ε x : ℝ} (he : 0 < ε) (hx : 0 ≤ x) :
    Integrable (fun z => loss (x*z)) (b.rate ε) ∧
    b.drift ε*x - (∫ z, loss (x*z) ∂b.rate ε) = b.symbol ε x := by
  cases b with
  | linear => simp [Branch.rate,Branch.drift,Branch.symbol]
  | stable a =>
    have hi : Integrable (fun z => rem (x*z)) ((Branch.stable a).rate ε) :=
      (laplace_compensator a hx).1.restrict
    have hz := ((Branch.stable a).first he).1.const_mul x
    have eq : (fun z => loss (x*z)) = fun z => x*z - rem (x*z) := by
      funext z
      unfold loss rem
      ring
    rw [eq]
    refine ⟨hz.sub hi,?_⟩
    rw [integral_sub hz hi, integral_const_mul, Branch.symbol]
    simp only [Branch.drift,Branch.rate,mul_comm x,sub_sub_cancel]

end G04.Dual
#print axioms G04.Dual.loss_identity_at
