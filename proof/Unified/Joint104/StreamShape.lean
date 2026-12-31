import Unified.Joint104.AllRuns
import Unified.Joint104.ParamLayout01
import Unified.Joint104.ParamLayout02
import Unified.Joint104.ParamLayout03
import Unified.Joint104.ParamLayout04
import Unified.Joint104.ParamLayout05
import Unified.Joint104.ParamLayout06
import Unified.Joint104.ParamLayout07
import Unified.Joint104.ParamLayout08
import Unified.Joint104.ParamLayout10
import Unified.Joint104.ParamLayout11
import Unified.Joint104.ParamLayout12
import Unified.Joint104.ParamLayout13
import Unified.Joint104.ParamLayout14
import Unified.Joint104.ParamLayout15
import Unified.Joint104.ParamLayout16
import Unified.Joint104.ParamLayout17
import Unified.Joint104.ParamLayout18
import Unified.Joint104.ParamLayout19
import Unified.Joint104.ParamLayout20
import Unified.Joint104.ParamLayout21
import Unified.Joint104.ParamLayout22
import Unified.Joint104.ParamLayout23
import Unified.Joint104.ParamLayout24
import Unified.Joint104.ParamLayout25
import Unified.Joint104.ParamLayout26
import Unified.Joint104.ParamLayout27
import Unified.Joint104.ParamLayout28
import Unified.Joint104.ParamLayout29
import Unified.Joint104.ParamLayout30
import Unified.Joint104.ParamLayout31
import Unified.Joint104.ParamLayout32
import Unified.Joint104.ParamLayout33
import Unified.Joint104.ParamLayout34
import Unified.Joint104.ParamLayout35
import Unified.Joint104.ParamLayout36

namespace Joint104.Parameter
open Theory01.Usage Dual
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000
theorem layout : Layout leaves stream 35 :=
  stepBox (ls := leaves) checked01 layout01 (
  stepBox (ls := leaves) checked02 layout02 (
  stepBox (ls := leaves) checked03 layout03 (
  stepBox (ls := leaves) checked04 layout04 (
  stepBox (ls := leaves) checked05 layout05 (
  stepBox (ls := leaves) checked06 layout06 (
  stepBox (ls := leaves) checked07 layout07 (
  stepBox (ls := leaves) checked08 layout08 (
  stepBox (ls := leaves) checked10 layout10 (
  stepBox (ls := leaves) checked11 layout11 (
  stepBox (ls := leaves) checked12 layout12 (
  stepBox (ls := leaves) checked13 layout13 (
  stepBox (ls := leaves) checked14 layout14 (
  stepBox (ls := leaves) checked15 layout15 (
  stepBox (ls := leaves) checked16 layout16 (
  stepBox (ls := leaves) checked17 layout17 (
  stepBox (ls := leaves) checked18 layout18 (
  stepBox (ls := leaves) checked19 layout19 (
  stepBox (ls := leaves) checked20 layout20 (
  stepBox (ls := leaves) checked21 layout21 (
  stepBox (ls := leaves) checked22 layout22 (
  stepBox (ls := leaves) checked23 layout23 (
  stepBox (ls := leaves) checked24 layout24 (
  stepBox (ls := leaves) checked25 layout25 (
  stepBox (ls := leaves) checked26 layout26 (
  stepBox (ls := leaves) checked27 layout27 (
  stepBox (ls := leaves) checked28 layout28 (
  stepBox (ls := leaves) checked29 layout29 (
  stepBox (ls := leaves) checked30 layout30 (
  stepBox (ls := leaves) checked31 layout31 (
  stepBox (ls := leaves) checked32 layout32 (
  stepBox (ls := leaves) checked33 layout33 (
  stepBox (ls := leaves) checked34 layout34 (
  stepBox (ls := leaves) checked35 layout35 (
  stepBox (ls := leaves) checked36 layout36 (
  (show Layout leaves [] 0 from ⟨[],rfl,by simp⟩))))))))))))))))))))))))))))))))))))

theorem streamOrder : ∀ d ∈ payload.data, ExactOrder d (leaves d.box) := by
  obtain ⟨ds,t,all⟩ := layout
  obtain ⟨ms,r,_,_⟩ := dictionary
  have e := Option.some.inj (certified.literal.symm.trans (decode r t))
  rw [e]
  exact all
#print axioms streamOrder
end Joint104.Parameter
