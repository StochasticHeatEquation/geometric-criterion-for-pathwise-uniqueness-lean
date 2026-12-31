import Unified.Joint104.LagEval
import Unified.Joint104.Reduce13

-- Upstream/Cardinals13
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card13_0 : shortLag 13 lag13 0 90 = true := by decide +kernel
theorem card13_90 : shortLag 13 lag13 90 90 = true := by decide +kernel
theorem card13_180 : shortLag 13 lag13 180 90 = true := by decide +kernel
theorem card13_270 : shortLag 13 lag13 270 90 = true := by decide +kernel
theorem card13_360 : shortLag 13 lag13 360 90 = true := by decide +kernel
theorem card13_450 : shortLag 13 lag13 450 90 = true := by decide +kernel
theorem card13_540 : shortLag 13 lag13 540 90 = true := by decide +kernel
theorem card13_630 : shortLag 13 lag13 630 90 = true := by decide +kernel
theorem card13_720 : shortLag 13 lag13 720 90 = true := by decide +kernel
theorem card13_810 : shortLag 13 lag13 810 90 = true := by decide +kernel
theorem card13_900 : shortLag 13 lag13 900 90 = true := by decide +kernel
theorem card13_990 : shortLag 13 lag13 990 90 = true := by decide +kernel
theorem card13_1080 : shortLag 13 lag13 1080 90 = true := by decide +kernel
theorem card13_1170 : shortLag 13 lag13 1170 90 = true := by decide +kernel
theorem card13_1260 : shortLag 13 lag13 1260 90 = true := by decide +kernel
theorem card13_1350 : shortLag 13 lag13 1350 90 = true := by decide +kernel
theorem card13_1440 : shortLag 13 lag13 1440 90 = true := by decide +kernel
theorem card13_1530 : shortLag 13 lag13 1530 90 = true := by decide +kernel
theorem card13_1620 : shortLag 13 lag13 1620 90 = true := by decide +kernel
theorem cardWhole13 : LagPart 13 lag13 0 1710 :=
  (joinLag (lagPart card13_0) (joinLag (lagPart card13_90) (joinLag (lagPart card13_180) (joinLag (lagPart card13_270) (joinLag (lagPart card13_360) (joinLag (lagPart card13_450) (joinLag (lagPart card13_540) (joinLag (lagPart card13_630) (joinLag (lagPart card13_720) (joinLag (lagPart card13_810) (joinLag (lagPart card13_900) (joinLag (lagPart card13_990) (joinLag (lagPart card13_1080) (joinLag (lagPart card13_1170) (joinLag (lagPart card13_1260) (joinLag (lagPart card13_1350) (joinLag (lagPart card13_1440) (joinLag (lagPart card13_1530) (lagPart card13_1620)))))))))))))))))))
theorem earlyCardinal13 : LagComputed 13 lag13 :=
  finishLag lagOk13.1 (by decide +kernel) cardWhole13
#print axioms earlyCardinal13
end Joint104.Literal.Upstream
