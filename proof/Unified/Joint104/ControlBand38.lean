import Unified.Joint104.Transpose35

-- Upstream/Band38
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair38_0 : [0,1].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_2 : [2,3].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_4 : [4,5].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_6 : [6,7].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_8 : [8,9].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_10 : [10,11].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_12 : [12,13].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_14 : [14,15].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_16 : [16,17].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_18 : [18,19].all (byH data38 base35 3) = true := by decide +kernel
theorem pair38_20 : [20,21].all (byH data38 base35 3) = true := by decide +kernel
theorem cells38 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data38 base35 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair38_0) pair38_2) pair38_4) pair38_6) pair38_8) pair38_10) pair38_12) pair38_14) pair38_16) pair38_18) pair38_20
theorem rawSource38 : source data38 base35 3 :=
  bindSource (by decide +kernel) cells38
#print axioms rawSource38
end Joint104.Literal.ControlPack
