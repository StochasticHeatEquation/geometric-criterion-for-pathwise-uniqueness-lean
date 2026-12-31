import Unified.Joint104.LagEval
import Unified.Joint104.Reduce5

-- Upstream/Cardinals5
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card5_0 : shortLag 5 lag5 0 90 = true := by decide +kernel
theorem card5_90 : shortLag 5 lag5 90 90 = true := by decide +kernel
theorem card5_180 : shortLag 5 lag5 180 90 = true := by decide +kernel
theorem card5_270 : shortLag 5 lag5 270 90 = true := by decide +kernel
theorem card5_360 : shortLag 5 lag5 360 90 = true := by decide +kernel
theorem card5_450 : shortLag 5 lag5 450 90 = true := by decide +kernel
theorem card5_540 : shortLag 5 lag5 540 90 = true := by decide +kernel
theorem card5_630 : shortLag 5 lag5 630 90 = true := by decide +kernel
theorem card5_720 : shortLag 5 lag5 720 90 = true := by decide +kernel
theorem card5_810 : shortLag 5 lag5 810 90 = true := by decide +kernel
theorem card5_900 : shortLag 5 lag5 900 90 = true := by decide +kernel
theorem card5_990 : shortLag 5 lag5 990 90 = true := by decide +kernel
theorem card5_1080 : shortLag 5 lag5 1080 90 = true := by decide +kernel
theorem card5_1170 : shortLag 5 lag5 1170 90 = true := by decide +kernel
theorem card5_1260 : shortLag 5 lag5 1260 90 = true := by decide +kernel
theorem card5_1350 : shortLag 5 lag5 1350 90 = true := by decide +kernel
theorem card5_1440 : shortLag 5 lag5 1440 90 = true := by decide +kernel
theorem card5_1530 : shortLag 5 lag5 1530 90 = true := by decide +kernel
theorem card5_1620 : shortLag 5 lag5 1620 90 = true := by decide +kernel
theorem cardWhole5 : LagPart 5 lag5 0 1710 :=
  (joinLag (lagPart card5_0) (joinLag (lagPart card5_90) (joinLag (lagPart card5_180) (joinLag (lagPart card5_270) (joinLag (lagPart card5_360) (joinLag (lagPart card5_450) (joinLag (lagPart card5_540) (joinLag (lagPart card5_630) (joinLag (lagPart card5_720) (joinLag (lagPart card5_810) (joinLag (lagPart card5_900) (joinLag (lagPart card5_990) (joinLag (lagPart card5_1080) (joinLag (lagPart card5_1170) (joinLag (lagPart card5_1260) (joinLag (lagPart card5_1350) (joinLag (lagPart card5_1440) (joinLag (lagPart card5_1530) (lagPart card5_1620)))))))))))))))))))
theorem earlyCardinal5 : LagComputed 5 lag5 :=
  finishLag lagOk5.1 (by decide +kernel) cardWhole5
#print axioms earlyCardinal5
end Joint104.Literal.Upstream
