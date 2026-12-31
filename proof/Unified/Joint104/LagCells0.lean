import Unified.Joint104.LagEval
import Unified.Joint104.Reduce0

-- Upstream/Cardinals0
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card0_0 : shortLag 0 lag0 0 90 = true := by decide +kernel
theorem card0_90 : shortLag 0 lag0 90 90 = true := by decide +kernel
theorem card0_180 : shortLag 0 lag0 180 90 = true := by decide +kernel
theorem card0_270 : shortLag 0 lag0 270 90 = true := by decide +kernel
theorem card0_360 : shortLag 0 lag0 360 90 = true := by decide +kernel
theorem card0_450 : shortLag 0 lag0 450 90 = true := by decide +kernel
theorem card0_540 : shortLag 0 lag0 540 90 = true := by decide +kernel
theorem card0_630 : shortLag 0 lag0 630 90 = true := by decide +kernel
theorem card0_720 : shortLag 0 lag0 720 90 = true := by decide +kernel
theorem card0_810 : shortLag 0 lag0 810 90 = true := by decide +kernel
theorem card0_900 : shortLag 0 lag0 900 90 = true := by decide +kernel
theorem card0_990 : shortLag 0 lag0 990 90 = true := by decide +kernel
theorem card0_1080 : shortLag 0 lag0 1080 90 = true := by decide +kernel
theorem card0_1170 : shortLag 0 lag0 1170 90 = true := by decide +kernel
theorem card0_1260 : shortLag 0 lag0 1260 90 = true := by decide +kernel
theorem card0_1350 : shortLag 0 lag0 1350 90 = true := by decide +kernel
theorem card0_1440 : shortLag 0 lag0 1440 90 = true := by decide +kernel
theorem card0_1530 : shortLag 0 lag0 1530 90 = true := by decide +kernel
theorem card0_1620 : shortLag 0 lag0 1620 90 = true := by decide +kernel
theorem cardWhole0 : LagPart 0 lag0 0 1710 :=
  (joinLag (lagPart card0_0) (joinLag (lagPart card0_90) (joinLag (lagPart card0_180) (joinLag (lagPart card0_270) (joinLag (lagPart card0_360) (joinLag (lagPart card0_450) (joinLag (lagPart card0_540) (joinLag (lagPart card0_630) (joinLag (lagPart card0_720) (joinLag (lagPart card0_810) (joinLag (lagPart card0_900) (joinLag (lagPart card0_990) (joinLag (lagPart card0_1080) (joinLag (lagPart card0_1170) (joinLag (lagPart card0_1260) (joinLag (lagPart card0_1350) (joinLag (lagPart card0_1440) (joinLag (lagPart card0_1530) (lagPart card0_1620)))))))))))))))))))
theorem earlyCardinal0 : LagComputed 0 lag0 :=
  finishLag lagOk0.1 (by decide +kernel) cardWhole0
#print axioms earlyCardinal0
end Joint104.Literal.Upstream
