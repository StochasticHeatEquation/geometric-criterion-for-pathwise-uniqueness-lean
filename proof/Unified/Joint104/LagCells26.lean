import Unified.Joint104.LagEval
import Unified.Joint104.Reduce26

-- Upstream/Cardinals26
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card26_0 : shortLag 26 lag26 0 90 = true := by decide +kernel
theorem card26_90 : shortLag 26 lag26 90 90 = true := by decide +kernel
theorem card26_180 : shortLag 26 lag26 180 90 = true := by decide +kernel
theorem card26_270 : shortLag 26 lag26 270 90 = true := by decide +kernel
theorem card26_360 : shortLag 26 lag26 360 90 = true := by decide +kernel
theorem card26_450 : shortLag 26 lag26 450 90 = true := by decide +kernel
theorem card26_540 : shortLag 26 lag26 540 90 = true := by decide +kernel
theorem card26_630 : shortLag 26 lag26 630 90 = true := by decide +kernel
theorem card26_720 : shortLag 26 lag26 720 90 = true := by decide +kernel
theorem card26_810 : shortLag 26 lag26 810 90 = true := by decide +kernel
theorem card26_900 : shortLag 26 lag26 900 90 = true := by decide +kernel
theorem card26_990 : shortLag 26 lag26 990 90 = true := by decide +kernel
theorem card26_1080 : shortLag 26 lag26 1080 90 = true := by decide +kernel
theorem card26_1170 : shortLag 26 lag26 1170 90 = true := by decide +kernel
theorem card26_1260 : shortLag 26 lag26 1260 90 = true := by decide +kernel
theorem card26_1350 : shortLag 26 lag26 1350 90 = true := by decide +kernel
theorem card26_1440 : shortLag 26 lag26 1440 90 = true := by decide +kernel
theorem card26_1530 : shortLag 26 lag26 1530 90 = true := by decide +kernel
theorem card26_1620 : shortLag 26 lag26 1620 90 = true := by decide +kernel
theorem cardWhole26 : LagPart 26 lag26 0 1710 :=
  (joinLag (lagPart card26_0) (joinLag (lagPart card26_90) (joinLag (lagPart card26_180) (joinLag (lagPart card26_270) (joinLag (lagPart card26_360) (joinLag (lagPart card26_450) (joinLag (lagPart card26_540) (joinLag (lagPart card26_630) (joinLag (lagPart card26_720) (joinLag (lagPart card26_810) (joinLag (lagPart card26_900) (joinLag (lagPart card26_990) (joinLag (lagPart card26_1080) (joinLag (lagPart card26_1170) (joinLag (lagPart card26_1260) (joinLag (lagPart card26_1350) (joinLag (lagPart card26_1440) (joinLag (lagPart card26_1530) (lagPart card26_1620)))))))))))))))))))
theorem earlyCardinal26 : LagComputed 26 lag26 :=
  finishLag lagOk26.1 (by decide +kernel) cardWhole26
#print axioms earlyCardinal26
end Joint104.Literal.Upstream
