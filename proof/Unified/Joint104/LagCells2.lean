import Unified.Joint104.LagEval
import Unified.Joint104.Reduce2

-- Upstream/Cardinals2
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card2_0 : shortLag 2 lag2 0 90 = true := by decide +kernel
theorem card2_90 : shortLag 2 lag2 90 90 = true := by decide +kernel
theorem card2_180 : shortLag 2 lag2 180 90 = true := by decide +kernel
theorem card2_270 : shortLag 2 lag2 270 90 = true := by decide +kernel
theorem card2_360 : shortLag 2 lag2 360 90 = true := by decide +kernel
theorem card2_450 : shortLag 2 lag2 450 90 = true := by decide +kernel
theorem card2_540 : shortLag 2 lag2 540 90 = true := by decide +kernel
theorem card2_630 : shortLag 2 lag2 630 90 = true := by decide +kernel
theorem card2_720 : shortLag 2 lag2 720 90 = true := by decide +kernel
theorem card2_810 : shortLag 2 lag2 810 90 = true := by decide +kernel
theorem card2_900 : shortLag 2 lag2 900 90 = true := by decide +kernel
theorem card2_990 : shortLag 2 lag2 990 90 = true := by decide +kernel
theorem card2_1080 : shortLag 2 lag2 1080 90 = true := by decide +kernel
theorem card2_1170 : shortLag 2 lag2 1170 90 = true := by decide +kernel
theorem card2_1260 : shortLag 2 lag2 1260 90 = true := by decide +kernel
theorem card2_1350 : shortLag 2 lag2 1350 90 = true := by decide +kernel
theorem card2_1440 : shortLag 2 lag2 1440 90 = true := by decide +kernel
theorem card2_1530 : shortLag 2 lag2 1530 90 = true := by decide +kernel
theorem card2_1620 : shortLag 2 lag2 1620 90 = true := by decide +kernel
theorem cardWhole2 : LagPart 2 lag2 0 1710 :=
  (joinLag (lagPart card2_0) (joinLag (lagPart card2_90) (joinLag (lagPart card2_180) (joinLag (lagPart card2_270) (joinLag (lagPart card2_360) (joinLag (lagPart card2_450) (joinLag (lagPart card2_540) (joinLag (lagPart card2_630) (joinLag (lagPart card2_720) (joinLag (lagPart card2_810) (joinLag (lagPart card2_900) (joinLag (lagPart card2_990) (joinLag (lagPart card2_1080) (joinLag (lagPart card2_1170) (joinLag (lagPart card2_1260) (joinLag (lagPart card2_1350) (joinLag (lagPart card2_1440) (joinLag (lagPart card2_1530) (lagPart card2_1620)))))))))))))))))))
theorem earlyCardinal2 : LagComputed 2 lag2 :=
  finishLag lagOk2.1 (by decide +kernel) cardWhole2
#print axioms earlyCardinal2
end Joint104.Literal.Upstream
