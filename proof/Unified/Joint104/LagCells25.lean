import Unified.Joint104.LagEval
import Unified.Joint104.Reduce25

-- Upstream/Cardinals25
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card25_0 : shortLag 25 lag25 0 90 = true := by decide +kernel
theorem card25_90 : shortLag 25 lag25 90 90 = true := by decide +kernel
theorem card25_180 : shortLag 25 lag25 180 90 = true := by decide +kernel
theorem card25_270 : shortLag 25 lag25 270 90 = true := by decide +kernel
theorem card25_360 : shortLag 25 lag25 360 90 = true := by decide +kernel
theorem card25_450 : shortLag 25 lag25 450 90 = true := by decide +kernel
theorem card25_540 : shortLag 25 lag25 540 90 = true := by decide +kernel
theorem card25_630 : shortLag 25 lag25 630 90 = true := by decide +kernel
theorem card25_720 : shortLag 25 lag25 720 90 = true := by decide +kernel
theorem card25_810 : shortLag 25 lag25 810 90 = true := by decide +kernel
theorem card25_900 : shortLag 25 lag25 900 90 = true := by decide +kernel
theorem card25_990 : shortLag 25 lag25 990 90 = true := by decide +kernel
theorem card25_1080 : shortLag 25 lag25 1080 90 = true := by decide +kernel
theorem card25_1170 : shortLag 25 lag25 1170 90 = true := by decide +kernel
theorem card25_1260 : shortLag 25 lag25 1260 90 = true := by decide +kernel
theorem card25_1350 : shortLag 25 lag25 1350 90 = true := by decide +kernel
theorem card25_1440 : shortLag 25 lag25 1440 90 = true := by decide +kernel
theorem card25_1530 : shortLag 25 lag25 1530 90 = true := by decide +kernel
theorem card25_1620 : shortLag 25 lag25 1620 90 = true := by decide +kernel
theorem cardWhole25 : LagPart 25 lag25 0 1710 :=
  (joinLag (lagPart card25_0) (joinLag (lagPart card25_90) (joinLag (lagPart card25_180) (joinLag (lagPart card25_270) (joinLag (lagPart card25_360) (joinLag (lagPart card25_450) (joinLag (lagPart card25_540) (joinLag (lagPart card25_630) (joinLag (lagPart card25_720) (joinLag (lagPart card25_810) (joinLag (lagPart card25_900) (joinLag (lagPart card25_990) (joinLag (lagPart card25_1080) (joinLag (lagPart card25_1170) (joinLag (lagPart card25_1260) (joinLag (lagPart card25_1350) (joinLag (lagPart card25_1440) (joinLag (lagPart card25_1530) (lagPart card25_1620)))))))))))))))))))
theorem earlyCardinal25 : LagComputed 25 lag25 :=
  finishLag lagOk25.1 (by decide +kernel) cardWhole25
#print axioms earlyCardinal25
end Joint104.Literal.Upstream
