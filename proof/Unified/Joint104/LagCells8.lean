import Unified.Joint104.LagEval
import Unified.Joint104.Reduce8

-- Upstream/Cardinals8
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card8_0 : shortLag 8 lag8 0 90 = true := by decide +kernel
theorem card8_90 : shortLag 8 lag8 90 90 = true := by decide +kernel
theorem card8_180 : shortLag 8 lag8 180 90 = true := by decide +kernel
theorem card8_270 : shortLag 8 lag8 270 90 = true := by decide +kernel
theorem card8_360 : shortLag 8 lag8 360 90 = true := by decide +kernel
theorem card8_450 : shortLag 8 lag8 450 90 = true := by decide +kernel
theorem card8_540 : shortLag 8 lag8 540 90 = true := by decide +kernel
theorem card8_630 : shortLag 8 lag8 630 90 = true := by decide +kernel
theorem card8_720 : shortLag 8 lag8 720 90 = true := by decide +kernel
theorem card8_810 : shortLag 8 lag8 810 90 = true := by decide +kernel
theorem card8_900 : shortLag 8 lag8 900 90 = true := by decide +kernel
theorem card8_990 : shortLag 8 lag8 990 90 = true := by decide +kernel
theorem card8_1080 : shortLag 8 lag8 1080 90 = true := by decide +kernel
theorem card8_1170 : shortLag 8 lag8 1170 90 = true := by decide +kernel
theorem card8_1260 : shortLag 8 lag8 1260 90 = true := by decide +kernel
theorem card8_1350 : shortLag 8 lag8 1350 90 = true := by decide +kernel
theorem card8_1440 : shortLag 8 lag8 1440 90 = true := by decide +kernel
theorem card8_1530 : shortLag 8 lag8 1530 90 = true := by decide +kernel
theorem card8_1620 : shortLag 8 lag8 1620 90 = true := by decide +kernel
theorem cardWhole8 : LagPart 8 lag8 0 1710 :=
  (joinLag (lagPart card8_0) (joinLag (lagPart card8_90) (joinLag (lagPart card8_180) (joinLag (lagPart card8_270) (joinLag (lagPart card8_360) (joinLag (lagPart card8_450) (joinLag (lagPart card8_540) (joinLag (lagPart card8_630) (joinLag (lagPart card8_720) (joinLag (lagPart card8_810) (joinLag (lagPart card8_900) (joinLag (lagPart card8_990) (joinLag (lagPart card8_1080) (joinLag (lagPart card8_1170) (joinLag (lagPart card8_1260) (joinLag (lagPart card8_1350) (joinLag (lagPart card8_1440) (joinLag (lagPart card8_1530) (lagPart card8_1620)))))))))))))))))))
theorem earlyCardinal8 : LagComputed 8 lag8 :=
  finishLag lagOk8.1 (by decide +kernel) cardWhole8
#print axioms earlyCardinal8
end Joint104.Literal.Upstream
