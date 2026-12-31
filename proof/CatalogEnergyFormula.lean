import Unified.Theory07.PerturbRows
noncomputable section
namespace L18Link19.Direct
open Real Unified.Theory07
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
theorem energy_slot_mul (j k : Fin 19) (c : ℝ) : slot k c j = c*slot k 1 j := by
  unfold slot
  split <;> simp
def energyPerturbFormula (b q p y u a : ℝ) (j : Fin 19) : ℝ :=
  let η := 1-y
  let τ := y/u
  let e := slot 0 1 j
  let t := slot 1 1 j
  let bb := slot 13 1 j-2*u*t+u*u*e
  let z := e-2*τ*t+τ*τ*slot 2 1 j+(τ*τ*bb)/(2*η)
  let f := (2*η-η*η)*slot 6 1 j-2*η*τ*slot 8 1 j-testM b*z-testS b*slot 5 1 j
  f+testS b*phiZero*(a*(linSlope p y*t-(linSlope p y-height p y)*u*e)-Lzero a q p*slot 9 1 j)

theorem energy_perturb_formula_eq (b q p y u a : ℝ) (j : Fin 19) :
    energyPerturbFormula b q p y u a j = perturbRow b q p y u a j := by
  unfold energyPerturbFormula perturbRow
  dsimp only
  conv_rhs => rw [energy_slot_mul j 0,energy_slot_mul j 1,energy_slot_mul j 2,energy_slot_mul j 5,energy_slot_mul j 6,energy_slot_mul j 8,energy_slot_mul j 9,energy_slot_mul j 13]
  unfold linOffset
  ring


#print axioms energy_perturb_formula_eq
end L18Link19.Direct
end
