import Unified.Joint104.LagEval
import Unified.Joint104.Reduce4

-- Upstream/Cardinals4
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card4_0 : shortLag 4 lag4 0 90 = true := by decide +kernel
theorem card4_90 : shortLag 4 lag4 90 90 = true := by decide +kernel
theorem card4_180 : shortLag 4 lag4 180 90 = true := by decide +kernel
theorem card4_270 : shortLag 4 lag4 270 90 = true := by decide +kernel
theorem card4_360 : shortLag 4 lag4 360 90 = true := by decide +kernel
theorem card4_450 : shortLag 4 lag4 450 90 = true := by decide +kernel
theorem card4_540 : shortLag 4 lag4 540 90 = true := by decide +kernel
theorem card4_630 : shortLag 4 lag4 630 90 = true := by decide +kernel
theorem card4_720 : shortLag 4 lag4 720 90 = true := by decide +kernel
theorem card4_810 : shortLag 4 lag4 810 90 = true := by decide +kernel
theorem card4_900 : shortLag 4 lag4 900 90 = true := by decide +kernel
theorem card4_990 : shortLag 4 lag4 990 90 = true := by decide +kernel
theorem card4_1080 : shortLag 4 lag4 1080 90 = true := by decide +kernel
theorem card4_1170 : shortLag 4 lag4 1170 90 = true := by decide +kernel
theorem card4_1260 : shortLag 4 lag4 1260 90 = true := by decide +kernel
theorem card4_1350 : shortLag 4 lag4 1350 90 = true := by decide +kernel
theorem card4_1440 : shortLag 4 lag4 1440 90 = true := by decide +kernel
theorem card4_1530 : shortLag 4 lag4 1530 90 = true := by decide +kernel
theorem card4_1620 : shortLag 4 lag4 1620 90 = true := by decide +kernel
theorem cardWhole4 : LagPart 4 lag4 0 1710 :=
  (joinLag (lagPart card4_0) (joinLag (lagPart card4_90) (joinLag (lagPart card4_180) (joinLag (lagPart card4_270) (joinLag (lagPart card4_360) (joinLag (lagPart card4_450) (joinLag (lagPart card4_540) (joinLag (lagPart card4_630) (joinLag (lagPart card4_720) (joinLag (lagPart card4_810) (joinLag (lagPart card4_900) (joinLag (lagPart card4_990) (joinLag (lagPart card4_1080) (joinLag (lagPart card4_1170) (joinLag (lagPart card4_1260) (joinLag (lagPart card4_1350) (joinLag (lagPart card4_1440) (joinLag (lagPart card4_1530) (lagPart card4_1620)))))))))))))))))))
theorem earlyCardinal4 : LagComputed 4 lag4 :=
  finishLag lagOk4.1 (by decide +kernel) cardWhole4
#print axioms earlyCardinal4
end Joint104.Literal.Upstream
