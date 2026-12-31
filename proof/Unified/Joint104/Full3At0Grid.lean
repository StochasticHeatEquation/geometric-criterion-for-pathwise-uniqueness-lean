import Unified.Joint104.RunPanel
import Unified.Joint104.RawPeak0
import Unified.Joint104.PositiveData02
import Unified.Joint104.ControlInput0
import Unified.Joint104.BasisBlock0
import Unified.Joint104.Leaves03

namespace Joint104.Control.Full3At0
open Literal Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000000
set_option Elab.async false
set_option pp.maxSteps 96

theorem allProducts : Products 0 data2 base0 vector0 42 :=
  checkedProducts input0 basis0 (by decide +kernel)
#print axioms allProducts
end Joint104.Control.Full3At0
