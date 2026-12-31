import Unified.Joint104.LagEval
import Unified.Joint104.Reduce14

-- Upstream/Cardinals14
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card14_0 : shortLag 14 lag14 0 90 = true := by decide +kernel
theorem card14_90 : shortLag 14 lag14 90 90 = true := by decide +kernel
theorem card14_180 : shortLag 14 lag14 180 90 = true := by decide +kernel
theorem card14_270 : shortLag 14 lag14 270 90 = true := by decide +kernel
theorem card14_360 : shortLag 14 lag14 360 90 = true := by decide +kernel
theorem card14_450 : shortLag 14 lag14 450 90 = true := by decide +kernel
theorem card14_540 : shortLag 14 lag14 540 90 = true := by decide +kernel
theorem card14_630 : shortLag 14 lag14 630 90 = true := by decide +kernel
theorem card14_720 : shortLag 14 lag14 720 90 = true := by decide +kernel
theorem card14_810 : shortLag 14 lag14 810 90 = true := by decide +kernel
theorem card14_900 : shortLag 14 lag14 900 90 = true := by decide +kernel
theorem card14_990 : shortLag 14 lag14 990 90 = true := by decide +kernel
theorem card14_1080 : shortLag 14 lag14 1080 90 = true := by decide +kernel
theorem card14_1170 : shortLag 14 lag14 1170 90 = true := by decide +kernel
theorem card14_1260 : shortLag 14 lag14 1260 90 = true := by decide +kernel
theorem card14_1350 : shortLag 14 lag14 1350 90 = true := by decide +kernel
theorem card14_1440 : shortLag 14 lag14 1440 90 = true := by decide +kernel
theorem card14_1530 : shortLag 14 lag14 1530 90 = true := by decide +kernel
theorem card14_1620 : shortLag 14 lag14 1620 90 = true := by decide +kernel
theorem cardWhole14 : LagPart 14 lag14 0 1710 :=
  (joinLag (lagPart card14_0) (joinLag (lagPart card14_90) (joinLag (lagPart card14_180) (joinLag (lagPart card14_270) (joinLag (lagPart card14_360) (joinLag (lagPart card14_450) (joinLag (lagPart card14_540) (joinLag (lagPart card14_630) (joinLag (lagPart card14_720) (joinLag (lagPart card14_810) (joinLag (lagPart card14_900) (joinLag (lagPart card14_990) (joinLag (lagPart card14_1080) (joinLag (lagPart card14_1170) (joinLag (lagPart card14_1260) (joinLag (lagPart card14_1350) (joinLag (lagPart card14_1440) (joinLag (lagPart card14_1530) (lagPart card14_1620)))))))))))))))))))
theorem earlyCardinal14 : LagComputed 14 lag14 :=
  finishLag lagOk14.1 (by decide +kernel) cardWhole14
#print axioms earlyCardinal14
end Joint104.Literal.Upstream
