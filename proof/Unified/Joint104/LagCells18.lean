import Unified.Joint104.LagEval
import Unified.Joint104.Reduce18

-- Upstream/Cardinals18
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card18_0 : shortLag 18 lag18 0 90 = true := by decide +kernel
theorem card18_90 : shortLag 18 lag18 90 90 = true := by decide +kernel
theorem card18_180 : shortLag 18 lag18 180 90 = true := by decide +kernel
theorem card18_270 : shortLag 18 lag18 270 90 = true := by decide +kernel
theorem card18_360 : shortLag 18 lag18 360 90 = true := by decide +kernel
theorem card18_450 : shortLag 18 lag18 450 90 = true := by decide +kernel
theorem card18_540 : shortLag 18 lag18 540 90 = true := by decide +kernel
theorem card18_630 : shortLag 18 lag18 630 90 = true := by decide +kernel
theorem card18_720 : shortLag 18 lag18 720 90 = true := by decide +kernel
theorem card18_810 : shortLag 18 lag18 810 90 = true := by decide +kernel
theorem card18_900 : shortLag 18 lag18 900 90 = true := by decide +kernel
theorem card18_990 : shortLag 18 lag18 990 90 = true := by decide +kernel
theorem card18_1080 : shortLag 18 lag18 1080 90 = true := by decide +kernel
theorem card18_1170 : shortLag 18 lag18 1170 90 = true := by decide +kernel
theorem card18_1260 : shortLag 18 lag18 1260 90 = true := by decide +kernel
theorem card18_1350 : shortLag 18 lag18 1350 90 = true := by decide +kernel
theorem card18_1440 : shortLag 18 lag18 1440 90 = true := by decide +kernel
theorem card18_1530 : shortLag 18 lag18 1530 90 = true := by decide +kernel
theorem card18_1620 : shortLag 18 lag18 1620 90 = true := by decide +kernel
theorem cardWhole18 : LagPart 18 lag18 0 1710 :=
  (joinLag (lagPart card18_0) (joinLag (lagPart card18_90) (joinLag (lagPart card18_180) (joinLag (lagPart card18_270) (joinLag (lagPart card18_360) (joinLag (lagPart card18_450) (joinLag (lagPart card18_540) (joinLag (lagPart card18_630) (joinLag (lagPart card18_720) (joinLag (lagPart card18_810) (joinLag (lagPart card18_900) (joinLag (lagPart card18_990) (joinLag (lagPart card18_1080) (joinLag (lagPart card18_1170) (joinLag (lagPart card18_1260) (joinLag (lagPart card18_1350) (joinLag (lagPart card18_1440) (joinLag (lagPart card18_1530) (lagPart card18_1620)))))))))))))))))))
theorem earlyCardinal18 : LagComputed 18 lag18 :=
  finishLag lagOk18.1 (by decide +kernel) cardWhole18
#print axioms earlyCardinal18
end Joint104.Literal.Upstream
