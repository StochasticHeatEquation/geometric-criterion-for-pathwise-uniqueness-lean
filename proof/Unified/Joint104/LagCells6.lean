import Unified.Joint104.LagEval
import Unified.Joint104.Reduce6

-- Upstream/Cardinals6
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card6_0 : shortLag 6 lag6 0 90 = true := by decide +kernel
theorem card6_90 : shortLag 6 lag6 90 90 = true := by decide +kernel
theorem card6_180 : shortLag 6 lag6 180 90 = true := by decide +kernel
theorem card6_270 : shortLag 6 lag6 270 90 = true := by decide +kernel
theorem card6_360 : shortLag 6 lag6 360 90 = true := by decide +kernel
theorem card6_450 : shortLag 6 lag6 450 90 = true := by decide +kernel
theorem card6_540 : shortLag 6 lag6 540 90 = true := by decide +kernel
theorem card6_630 : shortLag 6 lag6 630 90 = true := by decide +kernel
theorem card6_720 : shortLag 6 lag6 720 90 = true := by decide +kernel
theorem card6_810 : shortLag 6 lag6 810 90 = true := by decide +kernel
theorem card6_900 : shortLag 6 lag6 900 90 = true := by decide +kernel
theorem card6_990 : shortLag 6 lag6 990 90 = true := by decide +kernel
theorem card6_1080 : shortLag 6 lag6 1080 90 = true := by decide +kernel
theorem card6_1170 : shortLag 6 lag6 1170 90 = true := by decide +kernel
theorem card6_1260 : shortLag 6 lag6 1260 90 = true := by decide +kernel
theorem card6_1350 : shortLag 6 lag6 1350 90 = true := by decide +kernel
theorem card6_1440 : shortLag 6 lag6 1440 90 = true := by decide +kernel
theorem card6_1530 : shortLag 6 lag6 1530 90 = true := by decide +kernel
theorem card6_1620 : shortLag 6 lag6 1620 90 = true := by decide +kernel
theorem cardWhole6 : LagPart 6 lag6 0 1710 :=
  (joinLag (lagPart card6_0) (joinLag (lagPart card6_90) (joinLag (lagPart card6_180) (joinLag (lagPart card6_270) (joinLag (lagPart card6_360) (joinLag (lagPart card6_450) (joinLag (lagPart card6_540) (joinLag (lagPart card6_630) (joinLag (lagPart card6_720) (joinLag (lagPart card6_810) (joinLag (lagPart card6_900) (joinLag (lagPart card6_990) (joinLag (lagPart card6_1080) (joinLag (lagPart card6_1170) (joinLag (lagPart card6_1260) (joinLag (lagPart card6_1350) (joinLag (lagPart card6_1440) (joinLag (lagPart card6_1530) (lagPart card6_1620)))))))))))))))))))
theorem earlyCardinal6 : LagComputed 6 lag6 :=
  finishLag lagOk6.1 (by decide +kernel) cardWhole6
#print axioms earlyCardinal6
end Joint104.Literal.Upstream
