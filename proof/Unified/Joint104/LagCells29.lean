import Unified.Joint104.LagEval
import Unified.Joint104.Reduce29

-- Upstream/Cardinals29
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card29_0 : shortLag 29 lag29 0 90 = true := by decide +kernel
theorem card29_90 : shortLag 29 lag29 90 90 = true := by decide +kernel
theorem card29_180 : shortLag 29 lag29 180 90 = true := by decide +kernel
theorem card29_270 : shortLag 29 lag29 270 90 = true := by decide +kernel
theorem card29_360 : shortLag 29 lag29 360 90 = true := by decide +kernel
theorem card29_450 : shortLag 29 lag29 450 90 = true := by decide +kernel
theorem card29_540 : shortLag 29 lag29 540 90 = true := by decide +kernel
theorem card29_630 : shortLag 29 lag29 630 90 = true := by decide +kernel
theorem card29_720 : shortLag 29 lag29 720 90 = true := by decide +kernel
theorem card29_810 : shortLag 29 lag29 810 90 = true := by decide +kernel
theorem card29_900 : shortLag 29 lag29 900 90 = true := by decide +kernel
theorem card29_990 : shortLag 29 lag29 990 90 = true := by decide +kernel
theorem card29_1080 : shortLag 29 lag29 1080 90 = true := by decide +kernel
theorem card29_1170 : shortLag 29 lag29 1170 90 = true := by decide +kernel
theorem card29_1260 : shortLag 29 lag29 1260 90 = true := by decide +kernel
theorem card29_1350 : shortLag 29 lag29 1350 90 = true := by decide +kernel
theorem card29_1440 : shortLag 29 lag29 1440 90 = true := by decide +kernel
theorem card29_1530 : shortLag 29 lag29 1530 90 = true := by decide +kernel
theorem card29_1620 : shortLag 29 lag29 1620 90 = true := by decide +kernel
theorem cardWhole29 : LagPart 29 lag29 0 1710 :=
  (joinLag (lagPart card29_0) (joinLag (lagPart card29_90) (joinLag (lagPart card29_180) (joinLag (lagPart card29_270) (joinLag (lagPart card29_360) (joinLag (lagPart card29_450) (joinLag (lagPart card29_540) (joinLag (lagPart card29_630) (joinLag (lagPart card29_720) (joinLag (lagPart card29_810) (joinLag (lagPart card29_900) (joinLag (lagPart card29_990) (joinLag (lagPart card29_1080) (joinLag (lagPart card29_1170) (joinLag (lagPart card29_1260) (joinLag (lagPart card29_1350) (joinLag (lagPart card29_1440) (joinLag (lagPart card29_1530) (lagPart card29_1620)))))))))))))))))))
theorem earlyCardinal29 : LagComputed 29 lag29 :=
  finishLag lagOk29.1 (by decide +kernel) cardWhole29
#print axioms earlyCardinal29
end Joint104.Literal.Upstream
