import Unified.Joint104.Full3At0Grid

namespace Joint104.Control.Full3At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem result1 : PositivePanel box3 Local.inputs[2] data2 Leaves.box03 1 :=
  single (l := Leaves.leaf3_17) (i := 0) (start := 0) (by decide) (by decide) rfl
    allProducts (by decide) rfl rfl (by
      dsimp only [testLeaf,proposal]
      rw [parameterCharge_eq rawPeak0]
      decide +kernel)
#print axioms result1
end Joint104.Control.Full3At0
