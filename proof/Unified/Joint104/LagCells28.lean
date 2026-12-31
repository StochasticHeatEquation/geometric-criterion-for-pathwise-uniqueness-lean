import Unified.Joint104.LagEval
import Unified.Joint104.Reduce28

-- Upstream/Cardinals28
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card28_0 : shortLag 28 lag28 0 90 = true := by decide +kernel
theorem card28_90 : shortLag 28 lag28 90 90 = true := by decide +kernel
theorem card28_180 : shortLag 28 lag28 180 90 = true := by decide +kernel
theorem card28_270 : shortLag 28 lag28 270 90 = true := by decide +kernel
theorem card28_360 : shortLag 28 lag28 360 90 = true := by decide +kernel
theorem card28_450 : shortLag 28 lag28 450 90 = true := by decide +kernel
theorem card28_540 : shortLag 28 lag28 540 90 = true := by decide +kernel
theorem card28_630 : shortLag 28 lag28 630 90 = true := by decide +kernel
theorem card28_720 : shortLag 28 lag28 720 90 = true := by decide +kernel
theorem card28_810 : shortLag 28 lag28 810 90 = true := by decide +kernel
theorem card28_900 : shortLag 28 lag28 900 90 = true := by decide +kernel
theorem card28_990 : shortLag 28 lag28 990 90 = true := by decide +kernel
theorem card28_1080 : shortLag 28 lag28 1080 90 = true := by decide +kernel
theorem card28_1170 : shortLag 28 lag28 1170 90 = true := by decide +kernel
theorem card28_1260 : shortLag 28 lag28 1260 90 = true := by decide +kernel
theorem card28_1350 : shortLag 28 lag28 1350 90 = true := by decide +kernel
theorem card28_1440 : shortLag 28 lag28 1440 90 = true := by decide +kernel
theorem card28_1530 : shortLag 28 lag28 1530 90 = true := by decide +kernel
theorem card28_1620 : shortLag 28 lag28 1620 90 = true := by decide +kernel
theorem cardWhole28 : LagPart 28 lag28 0 1710 :=
  (joinLag (lagPart card28_0) (joinLag (lagPart card28_90) (joinLag (lagPart card28_180) (joinLag (lagPart card28_270) (joinLag (lagPart card28_360) (joinLag (lagPart card28_450) (joinLag (lagPart card28_540) (joinLag (lagPart card28_630) (joinLag (lagPart card28_720) (joinLag (lagPart card28_810) (joinLag (lagPart card28_900) (joinLag (lagPart card28_990) (joinLag (lagPart card28_1080) (joinLag (lagPart card28_1170) (joinLag (lagPart card28_1260) (joinLag (lagPart card28_1350) (joinLag (lagPart card28_1440) (joinLag (lagPart card28_1530) (lagPart card28_1620)))))))))))))))))))
theorem earlyCardinal28 : LagComputed 28 lag28 :=
  finishLag lagOk28.1 (by decide +kernel) cardWhole28
#print axioms earlyCardinal28
end Joint104.Literal.Upstream
