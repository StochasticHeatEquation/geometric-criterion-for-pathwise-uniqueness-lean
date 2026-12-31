import Unified.Joint104.LagEval
import Unified.Joint104.Reduce20

-- Upstream/Cardinals20
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card20_0 : shortLag 20 lag20 0 90 = true := by decide +kernel
theorem card20_90 : shortLag 20 lag20 90 90 = true := by decide +kernel
theorem card20_180 : shortLag 20 lag20 180 90 = true := by decide +kernel
theorem card20_270 : shortLag 20 lag20 270 90 = true := by decide +kernel
theorem card20_360 : shortLag 20 lag20 360 90 = true := by decide +kernel
theorem card20_450 : shortLag 20 lag20 450 90 = true := by decide +kernel
theorem card20_540 : shortLag 20 lag20 540 90 = true := by decide +kernel
theorem card20_630 : shortLag 20 lag20 630 90 = true := by decide +kernel
theorem card20_720 : shortLag 20 lag20 720 90 = true := by decide +kernel
theorem card20_810 : shortLag 20 lag20 810 90 = true := by decide +kernel
theorem card20_900 : shortLag 20 lag20 900 90 = true := by decide +kernel
theorem card20_990 : shortLag 20 lag20 990 90 = true := by decide +kernel
theorem card20_1080 : shortLag 20 lag20 1080 90 = true := by decide +kernel
theorem card20_1170 : shortLag 20 lag20 1170 90 = true := by decide +kernel
theorem card20_1260 : shortLag 20 lag20 1260 90 = true := by decide +kernel
theorem card20_1350 : shortLag 20 lag20 1350 90 = true := by decide +kernel
theorem card20_1440 : shortLag 20 lag20 1440 90 = true := by decide +kernel
theorem card20_1530 : shortLag 20 lag20 1530 90 = true := by decide +kernel
theorem card20_1620 : shortLag 20 lag20 1620 90 = true := by decide +kernel
theorem cardWhole20 : LagPart 20 lag20 0 1710 :=
  (joinLag (lagPart card20_0) (joinLag (lagPart card20_90) (joinLag (lagPart card20_180) (joinLag (lagPart card20_270) (joinLag (lagPart card20_360) (joinLag (lagPart card20_450) (joinLag (lagPart card20_540) (joinLag (lagPart card20_630) (joinLag (lagPart card20_720) (joinLag (lagPart card20_810) (joinLag (lagPart card20_900) (joinLag (lagPart card20_990) (joinLag (lagPart card20_1080) (joinLag (lagPart card20_1170) (joinLag (lagPart card20_1260) (joinLag (lagPart card20_1350) (joinLag (lagPart card20_1440) (joinLag (lagPart card20_1530) (lagPart card20_1620)))))))))))))))))))
theorem earlyCardinal20 : LagComputed 20 lag20 :=
  finishLag lagOk20.1 (by decide +kernel) cardWhole20
#print axioms earlyCardinal20
end Joint104.Literal.Upstream
