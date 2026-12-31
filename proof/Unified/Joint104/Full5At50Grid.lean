import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak50
import Unified.Joint104.PositiveData04
import Unified.Joint104.ControlInput50
import Unified.Joint104.BasisBlock50
import Unified.Joint104.Leaves05

namespace Joint104.Control.Full5At50
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem allProducts : Products 50 data4 base50 vector50 70 :=
  checkedProducts input50 basis50 (by decide +kernel)
#print axioms allProducts
end Joint104.Control.Full5At50
