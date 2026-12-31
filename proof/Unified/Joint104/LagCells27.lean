import Unified.Joint104.LagEval
import Unified.Joint104.Reduce27

-- Upstream/Cardinals27
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option Elab.async false
theorem card27_0 : shortLag 27 lag27 0 90 = true := by decide +kernel
theorem card27_90 : shortLag 27 lag27 90 90 = true := by decide +kernel
theorem card27_180 : shortLag 27 lag27 180 90 = true := by decide +kernel
theorem card27_270 : shortLag 27 lag27 270 90 = true := by decide +kernel
theorem card27_360 : shortLag 27 lag27 360 90 = true := by decide +kernel
theorem card27_450 : shortLag 27 lag27 450 90 = true := by decide +kernel
theorem card27_540 : shortLag 27 lag27 540 90 = true := by decide +kernel
theorem card27_630 : shortLag 27 lag27 630 90 = true := by decide +kernel
theorem card27_720 : shortLag 27 lag27 720 90 = true := by decide +kernel
theorem card27_810 : shortLag 27 lag27 810 90 = true := by decide +kernel
theorem card27_900 : shortLag 27 lag27 900 90 = true := by decide +kernel
theorem card27_990 : shortLag 27 lag27 990 90 = true := by decide +kernel
theorem card27_1080 : shortLag 27 lag27 1080 90 = true := by decide +kernel
theorem card27_1170 : shortLag 27 lag27 1170 90 = true := by decide +kernel
theorem card27_1260 : shortLag 27 lag27 1260 90 = true := by decide +kernel
theorem card27_1350 : shortLag 27 lag27 1350 90 = true := by decide +kernel
theorem card27_1440 : shortLag 27 lag27 1440 90 = true := by decide +kernel
theorem card27_1530 : shortLag 27 lag27 1530 90 = true := by decide +kernel
theorem card27_1620 : shortLag 27 lag27 1620 90 = true := by decide +kernel
theorem cardWhole27 : LagPart 27 lag27 0 1710 :=
  (joinLag (lagPart card27_0) (joinLag (lagPart card27_90) (joinLag (lagPart card27_180) (joinLag (lagPart card27_270) (joinLag (lagPart card27_360) (joinLag (lagPart card27_450) (joinLag (lagPart card27_540) (joinLag (lagPart card27_630) (joinLag (lagPart card27_720) (joinLag (lagPart card27_810) (joinLag (lagPart card27_900) (joinLag (lagPart card27_990) (joinLag (lagPart card27_1080) (joinLag (lagPart card27_1170) (joinLag (lagPart card27_1260) (joinLag (lagPart card27_1350) (joinLag (lagPart card27_1440) (joinLag (lagPart card27_1530) (lagPart card27_1620)))))))))))))))))))
theorem earlyCardinal27 : LagComputed 27 lag27 :=
  finishLag lagOk27.1 (by decide +kernel) cardWhole27
#print axioms earlyCardinal27
end Joint104.Literal.Upstream
