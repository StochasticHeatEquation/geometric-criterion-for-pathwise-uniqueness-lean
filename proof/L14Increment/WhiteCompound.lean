import L14Increment.WhiteSteps
import L14Increment.WhiteCompoundJoint

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteSteps
open SHEClosed.Actual SHEClosed.Actual.Tight SHEClosed.Actual.Limit PathSpace
open WhiteCompoundAux
set_option maxHeartbeats 180000

theorem symbol_eq (a : Stable.Index) (n : ℕ) (d t : ℝ) :
    let L := Band.white (k:=n+2) a (by omega)
    symbol a d t n = ∫ b in L.layer.S, WhiteCompoundAux.cumulant t (d * L.layer.tag b) ∂marks a := by
  intro L
  have e : (fun b => WhiteCompoundAux.cumulant t (d * L.layer.tag b)) =
      (fun b => let y := ((d*t*L.layer.tag b:ℝ):ℂ) * Complex.I
                Complex.exp y - 1 - y) := by
    funext b
    unfold WhiteCompoundAux.cumulant WhiteCompoundAux.phase
    rw [show t * (d * L.layer.tag b) = d * t * L.layer.tag b by ring]
  exact (congrArg (fun g : ℝ → ℂ => ∫ b in L.layer.S, g b ∂marks a) e).symm

theorem compound (a : Stable.Index) : Compound a := by
  intro Ω m P hP F hC hR D n ι hι hEq p w t
  let L := Band.white (k:=n+2) a (by omega)
  refine (layer_cf D L.layer p w t).trans ?_
  apply Finset.prod_congr rfl
  intro s _
  exact congrArg (fun z : ℂ => Complex.exp (((volume.real (piece (Tight.band ∘ p) s).carrier:ℝ):ℂ) * z))
    (symbol_eq a n (weightSum w s) t).symm

#print axioms symbol_eq
#print axioms compound
end SHEUnified.L14Increment.WhiteSteps
