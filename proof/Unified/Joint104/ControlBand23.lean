import Unified.Joint104.Transpose20

-- Upstream/Band23
namespace Joint104.Literal.ControlPack
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem pair23_0 : [0,1].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_2 : [2,3].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_4 : [4,5].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_6 : [6,7].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_8 : [8,9].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_10 : [10,11].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_12 : [12,13].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_14 : [14,15].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_16 : [16,17].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_18 : [18,19].all (byH data23 base20 3) = true := by decide +kernel
theorem pair23_20 : [20,21].all (byH data23 base20 3) = true := by decide +kernel
theorem cells23 : ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19] ++ [20,21] : List Nat).all (byH data23 base20 3) = true :=
  append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok (pair23_0) pair23_2) pair23_4) pair23_6) pair23_8) pair23_10) pair23_12) pair23_14) pair23_16) pair23_18) pair23_20
theorem rawSource23 : source data23 base20 3 :=
  bindSource (by decide +kernel) cells23
#print axioms rawSource23
end Joint104.Literal.ControlPack
