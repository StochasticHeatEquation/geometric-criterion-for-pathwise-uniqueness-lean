import Unified.Joint104.LagEval
import Unified.Joint104.Reduce22

-- Upstream/Cardinals22
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card22_0 : shortLag 22 lag22 0 90 = true := by decide +kernel
theorem card22_90 : shortLag 22 lag22 90 90 = true := by decide +kernel
theorem card22_180 : shortLag 22 lag22 180 90 = true := by decide +kernel
theorem card22_270 : shortLag 22 lag22 270 90 = true := by decide +kernel
theorem card22_360 : shortLag 22 lag22 360 90 = true := by decide +kernel
theorem card22_450 : shortLag 22 lag22 450 90 = true := by decide +kernel
theorem card22_540 : shortLag 22 lag22 540 90 = true := by decide +kernel
theorem card22_630 : shortLag 22 lag22 630 90 = true := by decide +kernel
theorem card22_720 : shortLag 22 lag22 720 90 = true := by decide +kernel
theorem card22_810 : shortLag 22 lag22 810 90 = true := by decide +kernel
theorem card22_900 : shortLag 22 lag22 900 90 = true := by decide +kernel
theorem card22_990 : shortLag 22 lag22 990 90 = true := by decide +kernel
theorem card22_1080 : shortLag 22 lag22 1080 90 = true := by decide +kernel
theorem card22_1170 : shortLag 22 lag22 1170 90 = true := by decide +kernel
theorem card22_1260 : shortLag 22 lag22 1260 90 = true := by decide +kernel
theorem card22_1350 : shortLag 22 lag22 1350 90 = true := by decide +kernel
theorem card22_1440 : shortLag 22 lag22 1440 90 = true := by decide +kernel
theorem card22_1530 : shortLag 22 lag22 1530 90 = true := by decide +kernel
theorem card22_1620 : shortLag 22 lag22 1620 90 = true := by decide +kernel
theorem cardWhole22 : LagPart 22 lag22 0 1710 :=
  (joinLag (lagPart card22_0) (joinLag (lagPart card22_90) (joinLag (lagPart card22_180) (joinLag (lagPart card22_270) (joinLag (lagPart card22_360) (joinLag (lagPart card22_450) (joinLag (lagPart card22_540) (joinLag (lagPart card22_630) (joinLag (lagPart card22_720) (joinLag (lagPart card22_810) (joinLag (lagPart card22_900) (joinLag (lagPart card22_990) (joinLag (lagPart card22_1080) (joinLag (lagPart card22_1170) (joinLag (lagPart card22_1260) (joinLag (lagPart card22_1350) (joinLag (lagPart card22_1440) (joinLag (lagPart card22_1530) (lagPart card22_1620)))))))))))))))))))
theorem earlyCardinal22 : LagComputed 22 lag22 :=
  finishLag lagOk22.1 (by decide +kernel) cardWhole22
#print axioms earlyCardinal22
end Joint104.Literal.Upstream
