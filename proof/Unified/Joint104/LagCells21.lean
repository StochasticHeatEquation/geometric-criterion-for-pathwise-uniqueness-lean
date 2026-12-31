import Unified.Joint104.LagEval
import Unified.Joint104.Reduce21

-- Upstream/Cardinals21
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card21_0 : shortLag 21 lag21 0 90 = true := by decide +kernel
theorem card21_90 : shortLag 21 lag21 90 90 = true := by decide +kernel
theorem card21_180 : shortLag 21 lag21 180 90 = true := by decide +kernel
theorem card21_270 : shortLag 21 lag21 270 90 = true := by decide +kernel
theorem card21_360 : shortLag 21 lag21 360 90 = true := by decide +kernel
theorem card21_450 : shortLag 21 lag21 450 90 = true := by decide +kernel
theorem card21_540 : shortLag 21 lag21 540 90 = true := by decide +kernel
theorem card21_630 : shortLag 21 lag21 630 90 = true := by decide +kernel
theorem card21_720 : shortLag 21 lag21 720 90 = true := by decide +kernel
theorem card21_810 : shortLag 21 lag21 810 90 = true := by decide +kernel
theorem card21_900 : shortLag 21 lag21 900 90 = true := by decide +kernel
theorem card21_990 : shortLag 21 lag21 990 90 = true := by decide +kernel
theorem card21_1080 : shortLag 21 lag21 1080 90 = true := by decide +kernel
theorem card21_1170 : shortLag 21 lag21 1170 90 = true := by decide +kernel
theorem card21_1260 : shortLag 21 lag21 1260 90 = true := by decide +kernel
theorem card21_1350 : shortLag 21 lag21 1350 90 = true := by decide +kernel
theorem card21_1440 : shortLag 21 lag21 1440 90 = true := by decide +kernel
theorem card21_1530 : shortLag 21 lag21 1530 90 = true := by decide +kernel
theorem card21_1620 : shortLag 21 lag21 1620 90 = true := by decide +kernel
theorem cardWhole21 : LagPart 21 lag21 0 1710 :=
  (joinLag (lagPart card21_0) (joinLag (lagPart card21_90) (joinLag (lagPart card21_180) (joinLag (lagPart card21_270) (joinLag (lagPart card21_360) (joinLag (lagPart card21_450) (joinLag (lagPart card21_540) (joinLag (lagPart card21_630) (joinLag (lagPart card21_720) (joinLag (lagPart card21_810) (joinLag (lagPart card21_900) (joinLag (lagPart card21_990) (joinLag (lagPart card21_1080) (joinLag (lagPart card21_1170) (joinLag (lagPart card21_1260) (joinLag (lagPart card21_1350) (joinLag (lagPart card21_1440) (joinLag (lagPart card21_1530) (lagPart card21_1620)))))))))))))))))))
theorem earlyCardinal21 : LagComputed 21 lag21 :=
  finishLag lagOk21.1 (by decide +kernel) cardWhole21
#print axioms earlyCardinal21
end Joint104.Literal.Upstream
