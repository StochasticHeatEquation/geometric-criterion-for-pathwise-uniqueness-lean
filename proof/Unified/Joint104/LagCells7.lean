import Unified.Joint104.LagEval
import Unified.Joint104.Reduce7

-- Upstream/Cardinals7
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card7_0 : shortLag 7 lag7 0 90 = true := by decide +kernel
theorem card7_90 : shortLag 7 lag7 90 90 = true := by decide +kernel
theorem card7_180 : shortLag 7 lag7 180 90 = true := by decide +kernel
theorem card7_270 : shortLag 7 lag7 270 90 = true := by decide +kernel
theorem card7_360 : shortLag 7 lag7 360 90 = true := by decide +kernel
theorem card7_450 : shortLag 7 lag7 450 90 = true := by decide +kernel
theorem card7_540 : shortLag 7 lag7 540 90 = true := by decide +kernel
theorem card7_630 : shortLag 7 lag7 630 90 = true := by decide +kernel
theorem card7_720 : shortLag 7 lag7 720 90 = true := by decide +kernel
theorem card7_810 : shortLag 7 lag7 810 90 = true := by decide +kernel
theorem card7_900 : shortLag 7 lag7 900 90 = true := by decide +kernel
theorem card7_990 : shortLag 7 lag7 990 90 = true := by decide +kernel
theorem card7_1080 : shortLag 7 lag7 1080 90 = true := by decide +kernel
theorem card7_1170 : shortLag 7 lag7 1170 90 = true := by decide +kernel
theorem card7_1260 : shortLag 7 lag7 1260 90 = true := by decide +kernel
theorem card7_1350 : shortLag 7 lag7 1350 90 = true := by decide +kernel
theorem card7_1440 : shortLag 7 lag7 1440 90 = true := by decide +kernel
theorem card7_1530 : shortLag 7 lag7 1530 90 = true := by decide +kernel
theorem card7_1620 : shortLag 7 lag7 1620 90 = true := by decide +kernel
theorem cardWhole7 : LagPart 7 lag7 0 1710 :=
  (joinLag (lagPart card7_0) (joinLag (lagPart card7_90) (joinLag (lagPart card7_180) (joinLag (lagPart card7_270) (joinLag (lagPart card7_360) (joinLag (lagPart card7_450) (joinLag (lagPart card7_540) (joinLag (lagPart card7_630) (joinLag (lagPart card7_720) (joinLag (lagPart card7_810) (joinLag (lagPart card7_900) (joinLag (lagPart card7_990) (joinLag (lagPart card7_1080) (joinLag (lagPart card7_1170) (joinLag (lagPart card7_1260) (joinLag (lagPart card7_1350) (joinLag (lagPart card7_1440) (joinLag (lagPart card7_1530) (lagPart card7_1620)))))))))))))))))))
theorem earlyCardinal7 : LagComputed 7 lag7 :=
  finishLag lagOk7.1 (by decide +kernel) cardWhole7
#print axioms earlyCardinal7
end Joint104.Literal.Upstream
