import Unified.Joint104.LagEval
import Unified.Joint104.Reduce30

-- Upstream/Cardinals30
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card30_0 : shortLag 30 lag30 0 90 = true := by decide +kernel
theorem card30_90 : shortLag 30 lag30 90 90 = true := by decide +kernel
theorem card30_180 : shortLag 30 lag30 180 90 = true := by decide +kernel
theorem card30_270 : shortLag 30 lag30 270 90 = true := by decide +kernel
theorem card30_360 : shortLag 30 lag30 360 90 = true := by decide +kernel
theorem card30_450 : shortLag 30 lag30 450 90 = true := by decide +kernel
theorem card30_540 : shortLag 30 lag30 540 90 = true := by decide +kernel
theorem card30_630 : shortLag 30 lag30 630 90 = true := by decide +kernel
theorem card30_720 : shortLag 30 lag30 720 90 = true := by decide +kernel
theorem card30_810 : shortLag 30 lag30 810 90 = true := by decide +kernel
theorem card30_900 : shortLag 30 lag30 900 90 = true := by decide +kernel
theorem card30_990 : shortLag 30 lag30 990 90 = true := by decide +kernel
theorem card30_1080 : shortLag 30 lag30 1080 90 = true := by decide +kernel
theorem card30_1170 : shortLag 30 lag30 1170 90 = true := by decide +kernel
theorem card30_1260 : shortLag 30 lag30 1260 90 = true := by decide +kernel
theorem card30_1350 : shortLag 30 lag30 1350 90 = true := by decide +kernel
theorem card30_1440 : shortLag 30 lag30 1440 90 = true := by decide +kernel
theorem card30_1530 : shortLag 30 lag30 1530 90 = true := by decide +kernel
theorem card30_1620 : shortLag 30 lag30 1620 90 = true := by decide +kernel
theorem cardWhole30 : LagPart 30 lag30 0 1710 :=
  (joinLag (lagPart card30_0) (joinLag (lagPart card30_90) (joinLag (lagPart card30_180) (joinLag (lagPart card30_270) (joinLag (lagPart card30_360) (joinLag (lagPart card30_450) (joinLag (lagPart card30_540) (joinLag (lagPart card30_630) (joinLag (lagPart card30_720) (joinLag (lagPart card30_810) (joinLag (lagPart card30_900) (joinLag (lagPart card30_990) (joinLag (lagPart card30_1080) (joinLag (lagPart card30_1170) (joinLag (lagPart card30_1260) (joinLag (lagPart card30_1350) (joinLag (lagPart card30_1440) (joinLag (lagPart card30_1530) (lagPart card30_1620)))))))))))))))))))
theorem earlyCardinal30 : LagComputed 30 lag30 :=
  finishLag lagOk30.1 (by decide +kernel) cardWhole30
#print axioms earlyCardinal30
end Joint104.Literal.Upstream
