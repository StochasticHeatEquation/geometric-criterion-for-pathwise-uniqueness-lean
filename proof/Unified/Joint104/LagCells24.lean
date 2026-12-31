import Unified.Joint104.LagEval
import Unified.Joint104.Reduce24

-- Upstream/Cardinals24
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card24_0 : shortLag 24 lag24 0 90 = true := by decide +kernel
theorem card24_90 : shortLag 24 lag24 90 90 = true := by decide +kernel
theorem card24_180 : shortLag 24 lag24 180 90 = true := by decide +kernel
theorem card24_270 : shortLag 24 lag24 270 90 = true := by decide +kernel
theorem card24_360 : shortLag 24 lag24 360 90 = true := by decide +kernel
theorem card24_450 : shortLag 24 lag24 450 90 = true := by decide +kernel
theorem card24_540 : shortLag 24 lag24 540 90 = true := by decide +kernel
theorem card24_630 : shortLag 24 lag24 630 90 = true := by decide +kernel
theorem card24_720 : shortLag 24 lag24 720 90 = true := by decide +kernel
theorem card24_810 : shortLag 24 lag24 810 90 = true := by decide +kernel
theorem card24_900 : shortLag 24 lag24 900 90 = true := by decide +kernel
theorem card24_990 : shortLag 24 lag24 990 90 = true := by decide +kernel
theorem card24_1080 : shortLag 24 lag24 1080 90 = true := by decide +kernel
theorem card24_1170 : shortLag 24 lag24 1170 90 = true := by decide +kernel
theorem card24_1260 : shortLag 24 lag24 1260 90 = true := by decide +kernel
theorem card24_1350 : shortLag 24 lag24 1350 90 = true := by decide +kernel
theorem card24_1440 : shortLag 24 lag24 1440 90 = true := by decide +kernel
theorem card24_1530 : shortLag 24 lag24 1530 90 = true := by decide +kernel
theorem card24_1620 : shortLag 24 lag24 1620 90 = true := by decide +kernel
theorem cardWhole24 : LagPart 24 lag24 0 1710 :=
  (joinLag (lagPart card24_0) (joinLag (lagPart card24_90) (joinLag (lagPart card24_180) (joinLag (lagPart card24_270) (joinLag (lagPart card24_360) (joinLag (lagPart card24_450) (joinLag (lagPart card24_540) (joinLag (lagPart card24_630) (joinLag (lagPart card24_720) (joinLag (lagPart card24_810) (joinLag (lagPart card24_900) (joinLag (lagPart card24_990) (joinLag (lagPart card24_1080) (joinLag (lagPart card24_1170) (joinLag (lagPart card24_1260) (joinLag (lagPart card24_1350) (joinLag (lagPart card24_1440) (joinLag (lagPart card24_1530) (lagPart card24_1620)))))))))))))))))))
theorem earlyCardinal24 : LagComputed 24 lag24 :=
  finishLag lagOk24.1 (by decide +kernel) cardWhole24
#print axioms earlyCardinal24
end Joint104.Literal.Upstream
