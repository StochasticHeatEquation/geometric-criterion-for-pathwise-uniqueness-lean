import Unified.Joint104.ControlLink

namespace Joint104.Literal.Cardinal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

/-- Undoing the unsigned offset gives the lower endpoints of every row
of the amplitude conversion matrix, including the negative entries. -/
theorem decode22 :
    (encoded (computed (nodes 22))).map (fun ws => ws.map (fun w : Nat => (w : Int) - 2^244)) =
      (rows (computed (nodes 22))).map (fun xs => xs.map Fixed.I.lo) := by
  rw [exact22]
  decide +kernel

#print axioms decode22
end Joint104.Literal.Cardinal

namespace Joint104.Literal.ControlPack
open Control

theorem decodedWeights {cfg : Nonzero.Config} (h : Nonzero.Converts cfg) :
    cfg.weights.map (fun ws => ws.map (fun w : Nat => (w : Int) - 2^244)) =
      (Cardinal.rows (Cardinal.computed (Cardinal.nodes 22))).map (fun xs => xs.map Fixed.I.lo) := by
  rw [h.1]
  exact Cardinal.decode22

/-- The basis size for the unshifted evaluation is measured over all 55 panels,
even when the later products concern only one block of five panels. -/
theorem actualCharges {d raw basis count cfg} (h : configCharges d raw basis count cfg) :
    cfg.f = parameterCharge d raw basis
      (combineSizes ((List.range 55).map
        (fun i => measure (basisPanel i (Cardinal.nodes 22))))) count ∧
    cfg.mb = (maximum (converted d raw basis count) : Int) := by
  rw [sharedSize]
  exact h

#print axioms decodedWeights
#print axioms actualCharges
end Joint104.Literal.ControlPack
