import Unified.Joint104.Reduce0
import Unified.Joint104.Reduce1
import Unified.Joint104.Reduce2
import Unified.Joint104.Reduce3
import Unified.Joint104.Reduce4
import Unified.Joint104.Reduce5
import Unified.Joint104.Reduce6
import Unified.Joint104.Reduce7
import Unified.Joint104.Reduce8
import Unified.Joint104.Reduce9
import Unified.Joint104.Reduce10
import Unified.Joint104.Reduce11
import Unified.Joint104.Reduce12
import Unified.Joint104.Reduce13
import Unified.Joint104.Reduce14
import Unified.Joint104.Reduce15
import Unified.Joint104.Reduce16
import Unified.Joint104.Reduce17
import Unified.Joint104.Reduce18
import Unified.Joint104.Reduce19
import Unified.Joint104.Reduce20
import Unified.Joint104.Reduce21
import Unified.Joint104.Reduce22
import Unified.Joint104.Reduce23
import Unified.Joint104.Reduce24
import Unified.Joint104.Reduce25
import Unified.Joint104.Reduce26
import Unified.Joint104.Reduce27
import Unified.Joint104.Reduce28
import Unified.Joint104.Reduce29
import Unified.Joint104.Reduce30
import Unified.Joint104.Reduce31

-- Upstream/AllReduced
namespace Joint104.Literal.Upstream
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
open Fixed
def earlyMatrix : List (List (Nat × Nat)) := [lag0,lag1,lag2,lag3,lag4,lag5,lag6,lag7,lag8,lag9,lag10,lag11,lag12,lag13,lag14,lag15,lag16,lag17,lag18,lag19,lag20,lag21,lag22,lag23,lag24,lag25,lag26,lag27,lag28,lag29,lag30,lag31]
theorem earlyDimensions : earlyMatrix.length = 32 ∧ reductionData.length = 1710 ∧
    earlyMatrix.length*247 = 7904 := ⟨rfl,reductionReady.1,rfl⟩
theorem everyReduction (i) (hi : i < 32) :
    ∃ xs, earlyMatrix[i]? = some xs ∧
      Reduced xs reductionData lagWidth lagMag redWidth redMag i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lag0,rfl,reduced0⟩
  · exact ⟨lag1,rfl,reduced1⟩
  · exact ⟨lag2,rfl,reduced2⟩
  · exact ⟨lag3,rfl,reduced3⟩
  · exact ⟨lag4,rfl,reduced4⟩
  · exact ⟨lag5,rfl,reduced5⟩
  · exact ⟨lag6,rfl,reduced6⟩
  · exact ⟨lag7,rfl,reduced7⟩
  · exact ⟨lag8,rfl,reduced8⟩
  · exact ⟨lag9,rfl,reduced9⟩
  · exact ⟨lag10,rfl,reduced10⟩
  · exact ⟨lag11,rfl,reduced11⟩
  · exact ⟨lag12,rfl,reduced12⟩
  · exact ⟨lag13,rfl,reduced13⟩
  · exact ⟨lag14,rfl,reduced14⟩
  · exact ⟨lag15,rfl,reduced15⟩
  · exact ⟨lag16,rfl,reduced16⟩
  · exact ⟨lag17,rfl,reduced17⟩
  · exact ⟨lag18,rfl,reduced18⟩
  · exact ⟨lag19,rfl,reduced19⟩
  · exact ⟨lag20,rfl,reduced20⟩
  · exact ⟨lag21,rfl,reduced21⟩
  · exact ⟨lag22,rfl,reduced22⟩
  · exact ⟨lag23,rfl,reduced23⟩
  · exact ⟨lag24,rfl,reduced24⟩
  · exact ⟨lag25,rfl,reduced25⟩
  · exact ⟨lag26,rfl,reduced26⟩
  · exact ⟨lag27,rfl,reduced27⟩
  · exact ⟨lag28,rfl,reduced28⟩
  · exact ⟨lag29,rfl,reduced29⟩
  · exact ⟨lag30,rfl,reduced30⟩
  · exact ⟨lag31,rfl,reduced31⟩
theorem earlyAll {i j : Nat} (hi : i < 32) (hj : j < 247) :
    ∃ xs, earlyMatrix[i]? = some xs ∧
      ∀ ps, Uses ps (earlyInputs reductionData xs j) →
      ∃ v w, Block.cols[i]? = some v ∧ permitted w rowWidth rowMagnitude ∧
        (Block.digit v j : Int)-S = w.lo ∧ w.lo*S ≤ Table.actual ps ∧ Table.actual ps ≤ w.hi*S := by
  obtain ⟨xs,eq,h⟩ := everyReduction i hi
  exact ⟨xs,eq,fun _ u => reducedEnclosure h hj u⟩
#print axioms everyReduction
#print axioms earlyAll
end Joint104.Literal.Upstream
