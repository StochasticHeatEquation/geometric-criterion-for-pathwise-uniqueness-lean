import Unified.Joint104.LagEval
import Unified.Joint104.Reduce17

-- Upstream/Cardinals17
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card17_0 : shortLag 17 lag17 0 90 = true := by decide +kernel
theorem card17_90 : shortLag 17 lag17 90 90 = true := by decide +kernel
theorem card17_180 : shortLag 17 lag17 180 90 = true := by decide +kernel
theorem card17_270 : shortLag 17 lag17 270 90 = true := by decide +kernel
theorem card17_360 : shortLag 17 lag17 360 90 = true := by decide +kernel
theorem card17_450 : shortLag 17 lag17 450 90 = true := by decide +kernel
theorem card17_540 : shortLag 17 lag17 540 90 = true := by decide +kernel
theorem card17_630 : shortLag 17 lag17 630 90 = true := by decide +kernel
theorem card17_720 : shortLag 17 lag17 720 90 = true := by decide +kernel
theorem card17_810 : shortLag 17 lag17 810 90 = true := by decide +kernel
theorem card17_900 : shortLag 17 lag17 900 90 = true := by decide +kernel
theorem card17_990 : shortLag 17 lag17 990 90 = true := by decide +kernel
theorem card17_1080 : shortLag 17 lag17 1080 90 = true := by decide +kernel
theorem card17_1170 : shortLag 17 lag17 1170 90 = true := by decide +kernel
theorem card17_1260 : shortLag 17 lag17 1260 90 = true := by decide +kernel
theorem card17_1350 : shortLag 17 lag17 1350 90 = true := by decide +kernel
theorem card17_1440 : shortLag 17 lag17 1440 90 = true := by decide +kernel
theorem card17_1530 : shortLag 17 lag17 1530 90 = true := by decide +kernel
theorem card17_1620 : shortLag 17 lag17 1620 90 = true := by decide +kernel
theorem cardWhole17 : LagPart 17 lag17 0 1710 :=
  (joinLag (lagPart card17_0) (joinLag (lagPart card17_90) (joinLag (lagPart card17_180) (joinLag (lagPart card17_270) (joinLag (lagPart card17_360) (joinLag (lagPart card17_450) (joinLag (lagPart card17_540) (joinLag (lagPart card17_630) (joinLag (lagPart card17_720) (joinLag (lagPart card17_810) (joinLag (lagPart card17_900) (joinLag (lagPart card17_990) (joinLag (lagPart card17_1080) (joinLag (lagPart card17_1170) (joinLag (lagPart card17_1260) (joinLag (lagPart card17_1350) (joinLag (lagPart card17_1440) (joinLag (lagPart card17_1530) (lagPart card17_1620)))))))))))))))))))
theorem earlyCardinal17 : LagComputed 17 lag17 :=
  finishLag lagOk17.1 (by decide +kernel) cardWhole17
#print axioms earlyCardinal17
end Joint104.Literal.Upstream
