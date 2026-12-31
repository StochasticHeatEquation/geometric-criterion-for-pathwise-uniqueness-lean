import Unified.Joint104.AllReduced
import Unified.Joint104.LagCells0
import Unified.Joint104.LagCells1
import Unified.Joint104.LagCells2
import Unified.Joint104.LagCells3
import Unified.Joint104.LagCells4
import Unified.Joint104.LagCells5
import Unified.Joint104.LagCells6
import Unified.Joint104.LagCells7
import Unified.Joint104.LagCells8
import Unified.Joint104.LagCells9
import Unified.Joint104.LagCells10
import Unified.Joint104.LagCells11
import Unified.Joint104.LagCells12
import Unified.Joint104.LagCells13
import Unified.Joint104.LagCells14
import Unified.Joint104.LagCells15
import Unified.Joint104.LagCells16
import Unified.Joint104.LagCells17
import Unified.Joint104.LagCells18
import Unified.Joint104.LagCells19
import Unified.Joint104.LagCells20
import Unified.Joint104.LagCells21
import Unified.Joint104.LagCells22
import Unified.Joint104.LagCells23
import Unified.Joint104.LagCells24
import Unified.Joint104.LagCells25
import Unified.Joint104.LagCells26
import Unified.Joint104.LagCells27
import Unified.Joint104.LagCells28
import Unified.Joint104.LagCells29
import Unified.Joint104.LagCells30
import Unified.Joint104.LagCells31

-- Upstream/AllCardinals
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem everyCardinal (i : Nat) (hi : i < 32) :
    ∃ xs, earlyMatrix[i]? = some xs ∧ Left xs lagWidth lagMag ∧ LagComputed i xs := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lag0,rfl,lagOk0,earlyCardinal0⟩
  · exact ⟨lag1,rfl,lagOk1,earlyCardinal1⟩
  · exact ⟨lag2,rfl,lagOk2,earlyCardinal2⟩
  · exact ⟨lag3,rfl,lagOk3,earlyCardinal3⟩
  · exact ⟨lag4,rfl,lagOk4,earlyCardinal4⟩
  · exact ⟨lag5,rfl,lagOk5,earlyCardinal5⟩
  · exact ⟨lag6,rfl,lagOk6,earlyCardinal6⟩
  · exact ⟨lag7,rfl,lagOk7,earlyCardinal7⟩
  · exact ⟨lag8,rfl,lagOk8,earlyCardinal8⟩
  · exact ⟨lag9,rfl,lagOk9,earlyCardinal9⟩
  · exact ⟨lag10,rfl,lagOk10,earlyCardinal10⟩
  · exact ⟨lag11,rfl,lagOk11,earlyCardinal11⟩
  · exact ⟨lag12,rfl,lagOk12,earlyCardinal12⟩
  · exact ⟨lag13,rfl,lagOk13,earlyCardinal13⟩
  · exact ⟨lag14,rfl,lagOk14,earlyCardinal14⟩
  · exact ⟨lag15,rfl,lagOk15,earlyCardinal15⟩
  · exact ⟨lag16,rfl,lagOk16,earlyCardinal16⟩
  · exact ⟨lag17,rfl,lagOk17,earlyCardinal17⟩
  · exact ⟨lag18,rfl,lagOk18,earlyCardinal18⟩
  · exact ⟨lag19,rfl,lagOk19,earlyCardinal19⟩
  · exact ⟨lag20,rfl,lagOk20,earlyCardinal20⟩
  · exact ⟨lag21,rfl,lagOk21,earlyCardinal21⟩
  · exact ⟨lag22,rfl,lagOk22,earlyCardinal22⟩
  · exact ⟨lag23,rfl,lagOk23,earlyCardinal23⟩
  · exact ⟨lag24,rfl,lagOk24,earlyCardinal24⟩
  · exact ⟨lag25,rfl,lagOk25,earlyCardinal25⟩
  · exact ⟨lag26,rfl,lagOk26,earlyCardinal26⟩
  · exact ⟨lag27,rfl,lagOk27,earlyCardinal27⟩
  · exact ⟨lag28,rfl,lagOk28,earlyCardinal28⟩
  · exact ⟨lag29,rfl,lagOk29,earlyCardinal29⟩
  · exact ⟨lag30,rfl,lagOk30,earlyCardinal30⟩
  · exact ⟨lag31,rfl,lagOk31,earlyCardinal31⟩

/-- A reconstructed early weight contributes to the same mesh location
in every row. The two endpoint weights are supplied by proved recurrences. -/

theorem reducedBasis {i j : Nat} (hi : i < 32) (hj : j < 247) :
    ∃ xs, earlyMatrix[i]? = some xs ∧ Left xs lagWidth lagMag ∧ LagComputed i xs ∧
      ∀ ps, Uses ps (earlyInputs reductionData xs j) →
      ∃ v w, Block.cols[i]? = some v ∧ permitted w rowWidth rowMagnitude ∧
        (Block.digit v j : Int)-S = w.lo ∧ w.lo*S ≤ Table.actual ps ∧ Table.actual ps ≤ w.hi*S := by
  obtain ⟨xs,hx,l,z⟩ := everyCardinal i hi
  obtain ⟨ys,hy,m⟩ := earlyAll hi hj
  rw [hx] at hy
  cases hy
  exact ⟨xs,hx,l,z,m⟩

#print axioms reducedBasis
end Joint104.Literal.Upstream
