import Unified.Joint104.LagEval
import Unified.Joint104.Reduce3

-- Upstream/Cardinals3
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card3_0 : shortLag 3 lag3 0 90 = true := by decide +kernel
theorem card3_90 : shortLag 3 lag3 90 90 = true := by decide +kernel
theorem card3_180 : shortLag 3 lag3 180 90 = true := by decide +kernel
theorem card3_270 : shortLag 3 lag3 270 90 = true := by decide +kernel
theorem card3_360 : shortLag 3 lag3 360 90 = true := by decide +kernel
theorem card3_450 : shortLag 3 lag3 450 90 = true := by decide +kernel
theorem card3_540 : shortLag 3 lag3 540 90 = true := by decide +kernel
theorem card3_630 : shortLag 3 lag3 630 90 = true := by decide +kernel
theorem card3_720 : shortLag 3 lag3 720 90 = true := by decide +kernel
theorem card3_810 : shortLag 3 lag3 810 90 = true := by decide +kernel
theorem card3_900 : shortLag 3 lag3 900 90 = true := by decide +kernel
theorem card3_990 : shortLag 3 lag3 990 90 = true := by decide +kernel
theorem card3_1080 : shortLag 3 lag3 1080 90 = true := by decide +kernel
theorem card3_1170 : shortLag 3 lag3 1170 90 = true := by decide +kernel
theorem card3_1260 : shortLag 3 lag3 1260 90 = true := by decide +kernel
theorem card3_1350 : shortLag 3 lag3 1350 90 = true := by decide +kernel
theorem card3_1440 : shortLag 3 lag3 1440 90 = true := by decide +kernel
theorem card3_1530 : shortLag 3 lag3 1530 90 = true := by decide +kernel
theorem card3_1620 : shortLag 3 lag3 1620 90 = true := by decide +kernel
theorem cardWhole3 : LagPart 3 lag3 0 1710 :=
  (joinLag (lagPart card3_0) (joinLag (lagPart card3_90) (joinLag (lagPart card3_180) (joinLag (lagPart card3_270) (joinLag (lagPart card3_360) (joinLag (lagPart card3_450) (joinLag (lagPart card3_540) (joinLag (lagPart card3_630) (joinLag (lagPart card3_720) (joinLag (lagPart card3_810) (joinLag (lagPart card3_900) (joinLag (lagPart card3_990) (joinLag (lagPart card3_1080) (joinLag (lagPart card3_1170) (joinLag (lagPart card3_1260) (joinLag (lagPart card3_1350) (joinLag (lagPart card3_1440) (joinLag (lagPart card3_1530) (lagPart card3_1620)))))))))))))))))))
theorem earlyCardinal3 : LagComputed 3 lag3 :=
  finishLag lagOk3.1 (by decide +kernel) cardWhole3
#print axioms earlyCardinal3
end Joint104.Literal.Upstream
