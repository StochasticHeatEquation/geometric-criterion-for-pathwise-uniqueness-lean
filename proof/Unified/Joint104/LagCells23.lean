import Unified.Joint104.LagEval
import Unified.Joint104.Reduce23

-- Upstream/Cardinals23
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card23_0 : shortLag 23 lag23 0 90 = true := by decide +kernel
theorem card23_90 : shortLag 23 lag23 90 90 = true := by decide +kernel
theorem card23_180 : shortLag 23 lag23 180 90 = true := by decide +kernel
theorem card23_270 : shortLag 23 lag23 270 90 = true := by decide +kernel
theorem card23_360 : shortLag 23 lag23 360 90 = true := by decide +kernel
theorem card23_450 : shortLag 23 lag23 450 90 = true := by decide +kernel
theorem card23_540 : shortLag 23 lag23 540 90 = true := by decide +kernel
theorem card23_630 : shortLag 23 lag23 630 90 = true := by decide +kernel
theorem card23_720 : shortLag 23 lag23 720 90 = true := by decide +kernel
theorem card23_810 : shortLag 23 lag23 810 90 = true := by decide +kernel
theorem card23_900 : shortLag 23 lag23 900 90 = true := by decide +kernel
theorem card23_990 : shortLag 23 lag23 990 90 = true := by decide +kernel
theorem card23_1080 : shortLag 23 lag23 1080 90 = true := by decide +kernel
theorem card23_1170 : shortLag 23 lag23 1170 90 = true := by decide +kernel
theorem card23_1260 : shortLag 23 lag23 1260 90 = true := by decide +kernel
theorem card23_1350 : shortLag 23 lag23 1350 90 = true := by decide +kernel
theorem card23_1440 : shortLag 23 lag23 1440 90 = true := by decide +kernel
theorem card23_1530 : shortLag 23 lag23 1530 90 = true := by decide +kernel
theorem card23_1620 : shortLag 23 lag23 1620 90 = true := by decide +kernel
theorem cardWhole23 : LagPart 23 lag23 0 1710 :=
  (joinLag (lagPart card23_0) (joinLag (lagPart card23_90) (joinLag (lagPart card23_180) (joinLag (lagPart card23_270) (joinLag (lagPart card23_360) (joinLag (lagPart card23_450) (joinLag (lagPart card23_540) (joinLag (lagPart card23_630) (joinLag (lagPart card23_720) (joinLag (lagPart card23_810) (joinLag (lagPart card23_900) (joinLag (lagPart card23_990) (joinLag (lagPart card23_1080) (joinLag (lagPart card23_1170) (joinLag (lagPart card23_1260) (joinLag (lagPart card23_1350) (joinLag (lagPart card23_1440) (joinLag (lagPart card23_1530) (lagPart card23_1620)))))))))))))))))))
theorem earlyCardinal23 : LagComputed 23 lag23 :=
  finishLag lagOk23.1 (by decide +kernel) cardWhole23
#print axioms earlyCardinal23
end Joint104.Literal.Upstream
