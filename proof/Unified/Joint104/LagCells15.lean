import Unified.Joint104.LagEval
import Unified.Joint104.Reduce15

-- Upstream/Cardinals15
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card15_0 : shortLag 15 lag15 0 90 = true := by decide +kernel
theorem card15_90 : shortLag 15 lag15 90 90 = true := by decide +kernel
theorem card15_180 : shortLag 15 lag15 180 90 = true := by decide +kernel
theorem card15_270 : shortLag 15 lag15 270 90 = true := by decide +kernel
theorem card15_360 : shortLag 15 lag15 360 90 = true := by decide +kernel
theorem card15_450 : shortLag 15 lag15 450 90 = true := by decide +kernel
theorem card15_540 : shortLag 15 lag15 540 90 = true := by decide +kernel
theorem card15_630 : shortLag 15 lag15 630 90 = true := by decide +kernel
theorem card15_720 : shortLag 15 lag15 720 90 = true := by decide +kernel
theorem card15_810 : shortLag 15 lag15 810 90 = true := by decide +kernel
theorem card15_900 : shortLag 15 lag15 900 90 = true := by decide +kernel
theorem card15_990 : shortLag 15 lag15 990 90 = true := by decide +kernel
theorem card15_1080 : shortLag 15 lag15 1080 90 = true := by decide +kernel
theorem card15_1170 : shortLag 15 lag15 1170 90 = true := by decide +kernel
theorem card15_1260 : shortLag 15 lag15 1260 90 = true := by decide +kernel
theorem card15_1350 : shortLag 15 lag15 1350 90 = true := by decide +kernel
theorem card15_1440 : shortLag 15 lag15 1440 90 = true := by decide +kernel
theorem card15_1530 : shortLag 15 lag15 1530 90 = true := by decide +kernel
theorem card15_1620 : shortLag 15 lag15 1620 90 = true := by decide +kernel
theorem cardWhole15 : LagPart 15 lag15 0 1710 :=
  (joinLag (lagPart card15_0) (joinLag (lagPart card15_90) (joinLag (lagPart card15_180) (joinLag (lagPart card15_270) (joinLag (lagPart card15_360) (joinLag (lagPart card15_450) (joinLag (lagPart card15_540) (joinLag (lagPart card15_630) (joinLag (lagPart card15_720) (joinLag (lagPart card15_810) (joinLag (lagPart card15_900) (joinLag (lagPart card15_990) (joinLag (lagPart card15_1080) (joinLag (lagPart card15_1170) (joinLag (lagPart card15_1260) (joinLag (lagPart card15_1350) (joinLag (lagPart card15_1440) (joinLag (lagPart card15_1530) (lagPart card15_1620)))))))))))))))))))
theorem earlyCardinal15 : LagComputed 15 lag15 :=
  finishLag lagOk15.1 (by decide +kernel) cardWhole15
#print axioms earlyCardinal15
end Joint104.Literal.Upstream
