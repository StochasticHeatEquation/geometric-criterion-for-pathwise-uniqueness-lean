import Unified.Joint104.Run01
import Unified.Joint104.Run02
import Unified.Joint104.Run03
import Unified.Joint104.Run04
import Unified.Joint104.Run05
import Unified.Joint104.Run06
import Unified.Joint104.Run07
import Unified.Joint104.Run08
import Unified.Joint104.Run10
import Unified.Joint104.Run11
import Unified.Joint104.Run12
import Unified.Joint104.Run13
import Unified.Joint104.Run14
import Unified.Joint104.Run15
import Unified.Joint104.Run16
import Unified.Joint104.Run17
import Unified.Joint104.Run18
import Unified.Joint104.Run19
import Unified.Joint104.Run20
import Unified.Joint104.Run21
import Unified.Joint104.Run22
import Unified.Joint104.Run23
import Unified.Joint104.Run24
import Unified.Joint104.Run25
import Unified.Joint104.Run26
import Unified.Joint104.Run27
import Unified.Joint104.Run28
import Unified.Joint104.Run29
import Unified.Joint104.Run30
import Unified.Joint104.Run31
import Unified.Joint104.Run32
import Unified.Joint104.Run33
import Unified.Joint104.Run34
import Unified.Joint104.Run35
import Unified.Joint104.Run36
import Unified.Joint104.Assemble
import Unified.Joint104.Indexes
namespace Joint104.Dual
open Theory01.Usage
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def leaves : Nat → List Literal.Lanes.Leaf
  | 1 => Leaves.box01
  | 2 => Leaves.box02
  | 3 => Leaves.box03
  | 4 => Leaves.box04
  | 5 => Leaves.box05
  | 6 => Leaves.box06
  | 7 => Leaves.box07
  | 8 => Leaves.box08
  | 10 => Leaves.box10
  | 11 => Leaves.box11
  | 12 => Leaves.box12
  | 13 => Leaves.box13
  | 14 => Leaves.box14
  | 15 => Leaves.box15
  | 16 => Leaves.box16
  | 17 => Leaves.box17
  | 18 => Leaves.box18
  | 19 => Leaves.box19
  | 20 => Leaves.box20
  | 21 => Leaves.box21
  | 22 => Leaves.box22
  | 23 => Leaves.box23
  | 24 => Leaves.box24
  | 25 => Leaves.box25
  | 26 => Leaves.box26
  | 27 => Leaves.box27
  | 28 => Leaves.box28
  | 29 => Leaves.box29
  | 30 => Leaves.box30
  | 31 => Leaves.box31
  | 32 => Leaves.box32
  | 33 => Leaves.box33
  | 34 => Leaves.box34
  | 35 => Leaves.box35
  | 36 => Leaves.box36
  | _ => []

theorem fullReplay : Complete base leaves stream 35 :=
  more (bank := base) (leaves := leaves) checked01 Leaves.passed01 run01 (
  more (bank := base) (leaves := leaves) checked02 Leaves.passed02 run02 (
  more (bank := base) (leaves := leaves) checked03 Leaves.passed03 run03 (
  more (bank := base) (leaves := leaves) checked04 Leaves.passed04 run04 (
  more (bank := base) (leaves := leaves) checked05 Leaves.passed05 run05 (
  more (bank := base) (leaves := leaves) checked06 Leaves.passed06 run06 (
  more (bank := base) (leaves := leaves) checked07 Leaves.passed07 run07 (
  more (bank := base) (leaves := leaves) checked08 Leaves.passed08 run08 (
  more (bank := base) (leaves := leaves) checked10 Leaves.passed10 run10 (
  more (bank := base) (leaves := leaves) checked11 Leaves.passed11 run11 (
  more (bank := base) (leaves := leaves) checked12 Leaves.passed12 run12 (
  more (bank := base) (leaves := leaves) checked13 Leaves.passed13 run13 (
  more (bank := base) (leaves := leaves) checked14 Leaves.passed14 run14 (
  more (bank := base) (leaves := leaves) checked15 Leaves.passed15 run15 (
  more (bank := base) (leaves := leaves) checked16 Leaves.passed16 run16 (
  more (bank := base) (leaves := leaves) checked17 Leaves.passed17 run17 (
  more (bank := base) (leaves := leaves) checked18 Leaves.passed18 run18 (
  more (bank := base) (leaves := leaves) checked19 Leaves.passed19 run19 (
  more (bank := base) (leaves := leaves) checked20 Leaves.passed20 run20 (
  more (bank := base) (leaves := leaves) checked21 Leaves.passed21 run21 (
  more (bank := base) (leaves := leaves) checked22 Leaves.passed22 run22 (
  more (bank := base) (leaves := leaves) checked23 Leaves.passed23 run23 (
  more (bank := base) (leaves := leaves) checked24 Leaves.passed24 run24 (
  more (bank := base) (leaves := leaves) checked25 Leaves.passed25 run25 (
  more (bank := base) (leaves := leaves) checked26 Leaves.passed26 run26 (
  more (bank := base) (leaves := leaves) checked27 Leaves.passed27 run27 (
  more (bank := base) (leaves := leaves) checked28 Leaves.passed28 run28 (
  more (bank := base) (leaves := leaves) checked29 Leaves.passed29 run29 (
  more (bank := base) (leaves := leaves) checked30 Leaves.passed30 run30 (
  more (bank := base) (leaves := leaves) checked31 Leaves.passed31 run31 (
  more (bank := base) (leaves := leaves) checked32 Leaves.passed32 run32 (
  more (bank := base) (leaves := leaves) checked33 Leaves.passed33 run33 (
  more (bank := base) (leaves := leaves) checked34 Leaves.passed34 run34 (
  more (bank := base) (leaves := leaves) checked35 Leaves.passed35 run35 (
  more (bank := base) (leaves := leaves) checked36 Leaves.passed36 run36 (
  done base leaves)))))))))))))))))))))))))))))))))))

theorem allRuns : ∀ d ∈ payload.data, Verified base leaves d :=
  sameBoxes fullReplay

#print axioms fullReplay
#print axioms allRuns
end Joint104.Dual
