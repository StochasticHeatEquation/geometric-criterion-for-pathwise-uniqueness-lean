import Unified.Joint104.LagEval
import Unified.Joint104.Reduce1

-- Upstream/Cardinals1
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card1_0 : shortLag 1 lag1 0 90 = true := by decide +kernel
theorem card1_90 : shortLag 1 lag1 90 90 = true := by decide +kernel
theorem card1_180 : shortLag 1 lag1 180 90 = true := by decide +kernel
theorem card1_270 : shortLag 1 lag1 270 90 = true := by decide +kernel
theorem card1_360 : shortLag 1 lag1 360 90 = true := by decide +kernel
theorem card1_450 : shortLag 1 lag1 450 90 = true := by decide +kernel
theorem card1_540 : shortLag 1 lag1 540 90 = true := by decide +kernel
theorem card1_630 : shortLag 1 lag1 630 90 = true := by decide +kernel
theorem card1_720 : shortLag 1 lag1 720 90 = true := by decide +kernel
theorem card1_810 : shortLag 1 lag1 810 90 = true := by decide +kernel
theorem card1_900 : shortLag 1 lag1 900 90 = true := by decide +kernel
theorem card1_990 : shortLag 1 lag1 990 90 = true := by decide +kernel
theorem card1_1080 : shortLag 1 lag1 1080 90 = true := by decide +kernel
theorem card1_1170 : shortLag 1 lag1 1170 90 = true := by decide +kernel
theorem card1_1260 : shortLag 1 lag1 1260 90 = true := by decide +kernel
theorem card1_1350 : shortLag 1 lag1 1350 90 = true := by decide +kernel
theorem card1_1440 : shortLag 1 lag1 1440 90 = true := by decide +kernel
theorem card1_1530 : shortLag 1 lag1 1530 90 = true := by decide +kernel
theorem card1_1620 : shortLag 1 lag1 1620 90 = true := by decide +kernel
theorem cardWhole1 : LagPart 1 lag1 0 1710 :=
  (joinLag (lagPart card1_0) (joinLag (lagPart card1_90) (joinLag (lagPart card1_180) (joinLag (lagPart card1_270) (joinLag (lagPart card1_360) (joinLag (lagPart card1_450) (joinLag (lagPart card1_540) (joinLag (lagPart card1_630) (joinLag (lagPart card1_720) (joinLag (lagPart card1_810) (joinLag (lagPart card1_900) (joinLag (lagPart card1_990) (joinLag (lagPart card1_1080) (joinLag (lagPart card1_1170) (joinLag (lagPart card1_1260) (joinLag (lagPart card1_1350) (joinLag (lagPart card1_1440) (joinLag (lagPart card1_1530) (lagPart card1_1620)))))))))))))))))))
theorem earlyCardinal1 : LagComputed 1 lag1 :=
  finishLag lagOk1.1 (by decide +kernel) cardWhole1
#print axioms earlyCardinal1
end Joint104.Literal.Upstream
