import Unified.Theory01.Directory
import Unified.Theory01.BoxSeries
import Unified.Theory01.Use02
import Unified.Theory01.Use03
import Unified.Theory01.Use04
import Unified.Theory01.Use05
import Unified.Theory01.Use06
import Unified.Theory01.Use07
import Unified.Theory01.Use08
import Unified.Theory01.Use10
import Unified.Theory01.Use11
import Unified.Theory01.Use12
import Unified.Theory01.Use13
import Unified.Theory01.Use14
import Unified.Theory01.Use15
import Unified.Theory01.Use16
import Unified.Theory01.Use17
import Unified.Theory01.Use18
import Unified.Theory01.Use19
import Unified.Theory01.Use20
import Unified.Theory01.Use21
import Unified.Theory01.Use22
import Unified.Theory01.Use23
import Unified.Theory01.Use24
import Unified.Theory01.Use25
import Unified.Theory01.Use26
import Unified.Theory01.Use27
import Unified.Theory01.Use28
import Unified.Theory01.Use29
import Unified.Theory01.Use30
import Unified.Theory01.Use31
import Unified.Theory01.Use32
import Unified.Theory01.Use33
import Unified.Theory01.Use34
import Unified.Theory01.Use35
import Unified.Theory01.Use36

/- External extraction boundary: cert-instance-proof.tex, Git
a94dc3c528360573521310fe7d431c1853507414, Block 6.
Whitespace removal and the base-31 unpacking are external. All 1,097,519
resulting integers are represented here, without dropping payloads.
SHA-256 of single-space decimal words (no trailing separator)
99edda3e56298d16f62d6d6e128ac60cd3596090d2c4283407b983d275d4cf3d.
The parser receives a single list, without offsets or a panel directory. -/
namespace Theory01.Usage
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

def stream := box01 ++ (box02 ++ (box03 ++ (box04 ++ (box05 ++ (box06 ++ (box07 ++ (box08 ++ (box10 ++ (box11 ++ (box12 ++ (box13 ++ (box14 ++ (box15 ++ (box16 ++ (box17 ++ (box18 ++ (box19 ++ (box20 ++ (box21 ++ (box22 ++ (box23 ++ (box24 ++ (box25 ++ (box26 ++ (box27 ++ (box28 ++ (box29 ++ (box30 ++ (box31 ++ (box32 ++ (box33 ++ (box34 ++ (box35 ++ (box36 ++ ([])))))))))))))))))))))))))))))))))))
def original := blockSix stream

def layout : List Pair := [(1, 829), (2, 822), (3, 763), (4, 638), (5, 505), (6, 796), (7, 564), (8, 850), (10, 686), (11, 825), (12, 827), (13, 792), (14, 871), (15, 775), (16, 517), (17, 607), (18, 519), (19, 566), (20, 675), (21, 652), (22, 769), (23, 752), (24, 737), (25, 771), (26, 750), (27, 799), (28, 792), (29, 787), (30, 811), (31, 831), (32, 804), (33, 793), (34, 795), (35, 794), (36, 806)]

theorem boxes : Series stream layout :=
  checked01.step (checked02.step (checked03.step (checked04.step (checked05.step (checked06.step (checked07.step (checked08.step (checked10.step (checked11.step (checked12.step (checked13.step (checked14.step (checked15.step (checked16.step (checked17.step (checked18.step (checked19.step (checked20.step (checked21.step (checked22.step (checked23.step (checked24.step (checked25.step (checked26.step (checked27.step (checked28.step (checked29.step (checked30.step (checked31.step (checked32.step (checked33.step (checked34.step (checked35.step (checked36.step (empty)))))))))))))))))))))))))))))))))))

theorem layout_exact : layout.length = 35 ∧ layout.map Prod.fst = ids := by decide +kernel

theorem allBoxes :
    ∃ ds, readAll original = some ((List.range 67).map extra,ds,[]) ∧
      ds.length = 35 ∧ ds.map label = layout ∧ Catalog ds := by
  obtain ⟨ds,h,eq,res⟩ := boxes
  rw [layout_exact.1] at h
  refine ⟨ds,directory_then h,many_length h,eq,?_,res⟩
  have p := congrArg (List.map Prod.fst) eq
  rw [List.map_map,layout_exact.2] at p
  exact p

/-- Every admissible box (1 through 36, omitting 9), with no
coverage hypothesis and no choice of a separate table per panel. -/
theorem whole :
    ∃ ds, readAll original = some ((List.range 67).map extra,ds,[]) ∧
      ∀ b : Box, ∃ d ∈ ds, d.box = b.val ∧ Resolved d ∧ ∀ e ∈ ds, e.box = b.val → e = d := by
  obtain ⟨ds,h,_,_,c⟩ := allBoxes
  exact ⟨ds,h,c.forBox⟩

#print axioms allBoxes
#print axioms whole
end Theory01.Usage
