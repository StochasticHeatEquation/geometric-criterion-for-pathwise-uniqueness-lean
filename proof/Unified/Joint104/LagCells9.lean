import Unified.Joint104.LagEval
import Unified.Joint104.Reduce9

-- Upstream/Cardinals9
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card9_0 : shortLag 9 lag9 0 90 = true := by decide +kernel
theorem card9_90 : shortLag 9 lag9 90 90 = true := by decide +kernel
theorem card9_180 : shortLag 9 lag9 180 90 = true := by decide +kernel
theorem card9_270 : shortLag 9 lag9 270 90 = true := by decide +kernel
theorem card9_360 : shortLag 9 lag9 360 90 = true := by decide +kernel
theorem card9_450 : shortLag 9 lag9 450 90 = true := by decide +kernel
theorem card9_540 : shortLag 9 lag9 540 90 = true := by decide +kernel
theorem card9_630 : shortLag 9 lag9 630 90 = true := by decide +kernel
theorem card9_720 : shortLag 9 lag9 720 90 = true := by decide +kernel
theorem card9_810 : shortLag 9 lag9 810 90 = true := by decide +kernel
theorem card9_900 : shortLag 9 lag9 900 90 = true := by decide +kernel
theorem card9_990 : shortLag 9 lag9 990 90 = true := by decide +kernel
theorem card9_1080 : shortLag 9 lag9 1080 90 = true := by decide +kernel
theorem card9_1170 : shortLag 9 lag9 1170 90 = true := by decide +kernel
theorem card9_1260 : shortLag 9 lag9 1260 90 = true := by decide +kernel
theorem card9_1350 : shortLag 9 lag9 1350 90 = true := by decide +kernel
theorem card9_1440 : shortLag 9 lag9 1440 90 = true := by decide +kernel
theorem card9_1530 : shortLag 9 lag9 1530 90 = true := by decide +kernel
theorem card9_1620 : shortLag 9 lag9 1620 90 = true := by decide +kernel
theorem cardWhole9 : LagPart 9 lag9 0 1710 :=
  (joinLag (lagPart card9_0) (joinLag (lagPart card9_90) (joinLag (lagPart card9_180) (joinLag (lagPart card9_270) (joinLag (lagPart card9_360) (joinLag (lagPart card9_450) (joinLag (lagPart card9_540) (joinLag (lagPart card9_630) (joinLag (lagPart card9_720) (joinLag (lagPart card9_810) (joinLag (lagPart card9_900) (joinLag (lagPart card9_990) (joinLag (lagPart card9_1080) (joinLag (lagPart card9_1170) (joinLag (lagPart card9_1260) (joinLag (lagPart card9_1350) (joinLag (lagPart card9_1440) (joinLag (lagPart card9_1530) (lagPart card9_1620)))))))))))))))))))
theorem earlyCardinal9 : LagComputed 9 lag9 :=
  finishLag lagOk9.1 (by decide +kernel) cardWhole9
#print axioms earlyCardinal9
end Joint104.Literal.Upstream
