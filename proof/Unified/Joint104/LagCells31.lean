import Unified.Joint104.LagEval
import Unified.Joint104.Reduce31

-- Upstream/Cardinals31
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card31_0 : shortLag 31 lag31 0 90 = true := by decide +kernel
theorem card31_90 : shortLag 31 lag31 90 90 = true := by decide +kernel
theorem card31_180 : shortLag 31 lag31 180 90 = true := by decide +kernel
theorem card31_270 : shortLag 31 lag31 270 90 = true := by decide +kernel
theorem card31_360 : shortLag 31 lag31 360 90 = true := by decide +kernel
theorem card31_450 : shortLag 31 lag31 450 90 = true := by decide +kernel
theorem card31_540 : shortLag 31 lag31 540 90 = true := by decide +kernel
theorem card31_630 : shortLag 31 lag31 630 90 = true := by decide +kernel
theorem card31_720 : shortLag 31 lag31 720 90 = true := by decide +kernel
theorem card31_810 : shortLag 31 lag31 810 90 = true := by decide +kernel
theorem card31_900 : shortLag 31 lag31 900 90 = true := by decide +kernel
theorem card31_990 : shortLag 31 lag31 990 90 = true := by decide +kernel
theorem card31_1080 : shortLag 31 lag31 1080 90 = true := by decide +kernel
theorem card31_1170 : shortLag 31 lag31 1170 90 = true := by decide +kernel
theorem card31_1260 : shortLag 31 lag31 1260 90 = true := by decide +kernel
theorem card31_1350 : shortLag 31 lag31 1350 90 = true := by decide +kernel
theorem card31_1440 : shortLag 31 lag31 1440 90 = true := by decide +kernel
theorem card31_1530 : shortLag 31 lag31 1530 90 = true := by decide +kernel
theorem card31_1620 : shortLag 31 lag31 1620 90 = true := by decide +kernel
theorem cardWhole31 : LagPart 31 lag31 0 1710 :=
  (joinLag (lagPart card31_0) (joinLag (lagPart card31_90) (joinLag (lagPart card31_180) (joinLag (lagPart card31_270) (joinLag (lagPart card31_360) (joinLag (lagPart card31_450) (joinLag (lagPart card31_540) (joinLag (lagPart card31_630) (joinLag (lagPart card31_720) (joinLag (lagPart card31_810) (joinLag (lagPart card31_900) (joinLag (lagPart card31_990) (joinLag (lagPart card31_1080) (joinLag (lagPart card31_1170) (joinLag (lagPart card31_1260) (joinLag (lagPart card31_1350) (joinLag (lagPart card31_1440) (joinLag (lagPart card31_1530) (lagPart card31_1620)))))))))))))))))))
theorem earlyCardinal31 : LagComputed 31 lag31 :=
  finishLag lagOk31.1 (by decide +kernel) cardWhole31
#print axioms earlyCardinal31
end Joint104.Literal.Upstream
