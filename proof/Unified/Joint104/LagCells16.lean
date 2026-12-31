import Unified.Joint104.LagEval
import Unified.Joint104.Reduce16

-- Upstream/Cardinals16
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card16_0 : shortLag 16 lag16 0 90 = true := by decide +kernel
theorem card16_90 : shortLag 16 lag16 90 90 = true := by decide +kernel
theorem card16_180 : shortLag 16 lag16 180 90 = true := by decide +kernel
theorem card16_270 : shortLag 16 lag16 270 90 = true := by decide +kernel
theorem card16_360 : shortLag 16 lag16 360 90 = true := by decide +kernel
theorem card16_450 : shortLag 16 lag16 450 90 = true := by decide +kernel
theorem card16_540 : shortLag 16 lag16 540 90 = true := by decide +kernel
theorem card16_630 : shortLag 16 lag16 630 90 = true := by decide +kernel
theorem card16_720 : shortLag 16 lag16 720 90 = true := by decide +kernel
theorem card16_810 : shortLag 16 lag16 810 90 = true := by decide +kernel
theorem card16_900 : shortLag 16 lag16 900 90 = true := by decide +kernel
theorem card16_990 : shortLag 16 lag16 990 90 = true := by decide +kernel
theorem card16_1080 : shortLag 16 lag16 1080 90 = true := by decide +kernel
theorem card16_1170 : shortLag 16 lag16 1170 90 = true := by decide +kernel
theorem card16_1260 : shortLag 16 lag16 1260 90 = true := by decide +kernel
theorem card16_1350 : shortLag 16 lag16 1350 90 = true := by decide +kernel
theorem card16_1440 : shortLag 16 lag16 1440 90 = true := by decide +kernel
theorem card16_1530 : shortLag 16 lag16 1530 90 = true := by decide +kernel
theorem card16_1620 : shortLag 16 lag16 1620 90 = true := by decide +kernel
theorem cardWhole16 : LagPart 16 lag16 0 1710 :=
  (joinLag (lagPart card16_0) (joinLag (lagPart card16_90) (joinLag (lagPart card16_180) (joinLag (lagPart card16_270) (joinLag (lagPart card16_360) (joinLag (lagPart card16_450) (joinLag (lagPart card16_540) (joinLag (lagPart card16_630) (joinLag (lagPart card16_720) (joinLag (lagPart card16_810) (joinLag (lagPart card16_900) (joinLag (lagPart card16_990) (joinLag (lagPart card16_1080) (joinLag (lagPart card16_1170) (joinLag (lagPart card16_1260) (joinLag (lagPart card16_1350) (joinLag (lagPart card16_1440) (joinLag (lagPart card16_1530) (lagPart card16_1620)))))))))))))))))))
theorem earlyCardinal16 : LagComputed 16 lag16 :=
  finishLag lagOk16.1 (by decide +kernel) cardWhole16
#print axioms earlyCardinal16
end Joint104.Literal.Upstream
