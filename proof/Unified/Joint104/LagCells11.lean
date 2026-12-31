import Unified.Joint104.LagEval
import Unified.Joint104.Reduce11

-- Upstream/Cardinals11
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card11_0 : shortLag 11 lag11 0 90 = true := by decide +kernel
theorem card11_90 : shortLag 11 lag11 90 90 = true := by decide +kernel
theorem card11_180 : shortLag 11 lag11 180 90 = true := by decide +kernel
theorem card11_270 : shortLag 11 lag11 270 90 = true := by decide +kernel
theorem card11_360 : shortLag 11 lag11 360 90 = true := by decide +kernel
theorem card11_450 : shortLag 11 lag11 450 90 = true := by decide +kernel
theorem card11_540 : shortLag 11 lag11 540 90 = true := by decide +kernel
theorem card11_630 : shortLag 11 lag11 630 90 = true := by decide +kernel
theorem card11_720 : shortLag 11 lag11 720 90 = true := by decide +kernel
theorem card11_810 : shortLag 11 lag11 810 90 = true := by decide +kernel
theorem card11_900 : shortLag 11 lag11 900 90 = true := by decide +kernel
theorem card11_990 : shortLag 11 lag11 990 90 = true := by decide +kernel
theorem card11_1080 : shortLag 11 lag11 1080 90 = true := by decide +kernel
theorem card11_1170 : shortLag 11 lag11 1170 90 = true := by decide +kernel
theorem card11_1260 : shortLag 11 lag11 1260 90 = true := by decide +kernel
theorem card11_1350 : shortLag 11 lag11 1350 90 = true := by decide +kernel
theorem card11_1440 : shortLag 11 lag11 1440 90 = true := by decide +kernel
theorem card11_1530 : shortLag 11 lag11 1530 90 = true := by decide +kernel
theorem card11_1620 : shortLag 11 lag11 1620 90 = true := by decide +kernel
theorem cardWhole11 : LagPart 11 lag11 0 1710 :=
  (joinLag (lagPart card11_0) (joinLag (lagPart card11_90) (joinLag (lagPart card11_180) (joinLag (lagPart card11_270) (joinLag (lagPart card11_360) (joinLag (lagPart card11_450) (joinLag (lagPart card11_540) (joinLag (lagPart card11_630) (joinLag (lagPart card11_720) (joinLag (lagPart card11_810) (joinLag (lagPart card11_900) (joinLag (lagPart card11_990) (joinLag (lagPart card11_1080) (joinLag (lagPart card11_1170) (joinLag (lagPart card11_1260) (joinLag (lagPart card11_1350) (joinLag (lagPart card11_1440) (joinLag (lagPart card11_1530) (lagPart card11_1620)))))))))))))))))))
theorem earlyCardinal11 : LagComputed 11 lag11 :=
  finishLag lagOk11.1 (by decide +kernel) cardWhole11
#print axioms earlyCardinal11
end Joint104.Literal.Upstream
