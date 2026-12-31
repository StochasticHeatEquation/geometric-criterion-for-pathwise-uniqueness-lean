import V19Weight42
import V19RealShift

noncomputable section
namespace V19Receipt
open SHEUnified.R1
set_option maxHeartbeats 570000
set_option maxRecDepth 8192

theorem interpreted (fast : Fast42) : Interpret actualL where
  W x b p _ _ hm hd hg := W_physical fast x b p hm hd hg
  C l p _ hm hden := C_physical l p hm hden
  U x b p _ _ hm hd hg := U_physical fast x b p hm hd hg
  H i v k p _ _ _ _ hw := H_physical i v k p hw

theorem physical_matrix (fast : Fast42) : MatrixPass table := original_matrix (interpreted fast)

#check @interpreted
#check @physical_matrix
#print axioms interpreted
#print axioms physical_matrix
end V19Receipt
