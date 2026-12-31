import Unified.Joint104.Gauss00
import Unified.Joint104.Gauss01
import Unified.Joint104.Gauss02
import Unified.Joint104.Gauss03
import Unified.Joint104.Gauss04
import Unified.Joint104.Gauss05
import Unified.Joint104.Gauss06
import Unified.Joint104.Gauss07
import Unified.Joint104.Gauss08
import Unified.Joint104.Gauss09
import Unified.Joint104.Gauss10
import Unified.Joint104.Gauss11
import Unified.Joint104.Gauss12
import Unified.Joint104.Gauss13
import Unified.Joint104.Gauss14
import Unified.Joint104.Gauss15
import Unified.Joint104.Gauss16
import Unified.Joint104.Gauss17
import Unified.Joint104.Gauss18
import Unified.Joint104.Gauss19
import Unified.Joint104.Gauss20
import Unified.Joint104.Gauss21
import Unified.Joint104.Gauss22
import Unified.Joint104.Gauss23
import Unified.Joint104.Gauss24
import Unified.Joint104.Gauss25
import Unified.Joint104.Gauss26
import Unified.Joint104.Gauss27
import Unified.Joint104.Gauss28
import Unified.Joint104.Gauss29
import Unified.Joint104.Gauss30
import Unified.Joint104.Gauss31
import Unified.Joint104.Ranges

namespace Joint104.Literal.AngularCompletion
open Fixed _root_.Joint104.Literal.Angular Joint104.Angular
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

theorem gaussianGrid : Known 0 4096 := (mergeGrid (mergeGrid (mergeGrid (mergeGrid (mergeGrid branch0 branch1) (mergeGrid branch2 branch3)) (mergeGrid (mergeGrid branch4 branch5) (mergeGrid branch6 branch7))) (mergeGrid (mergeGrid (mergeGrid branch8 branch9) (mergeGrid branch10 branch11)) (mergeGrid (mergeGrid branch12 branch13) (mergeGrid branch14 branch15)))) (mergeGrid (mergeGrid (mergeGrid (mergeGrid branch16 branch17) (mergeGrid branch18 branch19)) (mergeGrid (mergeGrid branch20 branch21) (mergeGrid branch22 branch23))) (mergeGrid (mergeGrid (mergeGrid branch24 branch25) (mergeGrid branch26 branch27)) (mergeGrid (mergeGrid branch28 branch29) (mergeGrid branch30 branch31)))))

theorem valid0 : Entries00.all validDomain = true := by decide +kernel
theorem valid1 : Entries01.all validDomain = true := by decide +kernel
theorem valid2 : Entries02.all validDomain = true := by decide +kernel
theorem valid3 : Entries03.all validDomain = true := by decide +kernel
theorem valid4 : Entries04.all validDomain = true := by decide +kernel
theorem valid5 : Entries05.all validDomain = true := by decide +kernel
theorem valid6 : Entries06.all validDomain = true := by decide +kernel
theorem valid7 : Entries07.all validDomain = true := by decide +kernel
theorem valid8 : Entries08.all validDomain = true := by decide +kernel
theorem valid9 : Entries09.all validDomain = true := by decide +kernel
theorem valid10 : Entries10.all validDomain = true := by decide +kernel
theorem valid11 : Entries11.all validDomain = true := by decide +kernel
theorem valid12 : Entries12.all validDomain = true := by decide +kernel
theorem valid13 : Entries13.all validDomain = true := by decide +kernel
theorem valid14 : Entries14.all validDomain = true := by decide +kernel
theorem valid15 : Entries15.all validDomain = true := by decide +kernel
theorem valid16 : Entries16.all validDomain = true := by decide +kernel
theorem valid17 : Entries17.all validDomain = true := by decide +kernel
theorem valid18 : Entries18.all validDomain = true := by decide +kernel

theorem checkedDomains : entries.all validDomain = true := by
  simp only [entries,List.all_append,valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8,valid9,valid10,valid11,valid12,valid13,valid14,valid15,valid16,valid17,valid18,Bool.and_true]

theorem domain {x} (hx : x ∈ entries) {f : Family} (hf : family x.out.family = some f)
    {e} (he : Bounds (guardOf x f) e) {k : Nat} (hk : k ≤ e.count.toNat) (second : Bool) :
    let g := guardOf x f
    0 < g.q ∧ 0 < (add one (rat g.j 1000)).lo ∧
    0 < (add one (mul (rat g.w g.q) (gaussian (nodeArgument k second)))).lo := by
  have c := List.all_eq_true.mp checkedDomains x hx
  simp only [validDomain,hf,decide_eq_true_eq] at c
  have hi := he.2.2.2.2.1
  exact denominators c (gaussianGrid k (Nat.zero_le _) (by omega) second)

#print axioms domain
end Joint104.Literal.AngularCompletion
