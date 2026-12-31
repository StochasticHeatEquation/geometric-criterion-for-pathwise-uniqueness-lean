import Unified.Joint104.ScaleInitial
import Unified.Joint104.ScalePage00
import Unified.Joint104.ScalePage01
import Unified.Joint104.ScalePage02
import Unified.Joint104.ScalePage03
import Unified.Joint104.ScalePage04
import Unified.Joint104.ScalePage05
import Unified.Joint104.ScalePage06
import Unified.Joint104.ScalePage07
import Unified.Joint104.ScalePage08
import Unified.Joint104.ScalePage09
import Unified.Joint104.ScalePage10
import Unified.Joint104.ScalePage11
import Unified.Joint104.ScalePage12
import Unified.Joint104.ScalePage13
import Unified.Joint104.ScalePage14
import Unified.Joint104.ScalePage15
import Unified.Joint104.ScalePage16
import Unified.Joint104.ScalePage17
import Unified.Joint104.ScalePage18
import Unified.Joint104.ScalePage19
import Unified.Joint104.ScalePage20
import Unified.Joint104.ScalePage21
import Unified.Joint104.ScalePage22
import Unified.Joint104.Joint

namespace Joint104.Base
open Theory01 Theory01.Framing Theory01.Usage

def lines := linesInitial ++ ((((linesPage00 ++ linesPage01) ++ (linesPage02 ++ (linesPage03 ++ linesPage04))) ++ ((linesPage05 ++ (linesPage06 ++ linesPage07)) ++ (linesPage08 ++ (linesPage09 ++ linesPage10)))) ++ (((linesPage11 ++ (linesPage12 ++ linesPage13)) ++ (linesPage14 ++ (linesPage15 ++ linesPage16))) ++ ((linesPage17 ++ (linesPage18 ++ linesPage19)) ++ (linesPage20 ++ (linesPage21 ++ linesPage22)))))

theorem all : test specs rows lines = true :=
  concat checkedInitial (concat (concat (concat (concat checkedPage00 checkedPage01) (concat checkedPage02 (concat checkedPage03 checkedPage04))) (concat (concat checkedPage05 (concat checkedPage06 checkedPage07)) (concat checkedPage08 (concat checkedPage09 checkedPage10)))) (concat (concat (concat checkedPage11 (concat checkedPage12 checkedPage13)) (concat checkedPage14 (concat checkedPage15 checkedPage16))) (concat (concat checkedPage17 (concat checkedPage18 checkedPage19)) (concat checkedPage20 (concat checkedPage21 checkedPage22)))))

theorem record {i c s v} (h : RecordAt specs rows i c s v) :
    ∃ z, lines[i]? = some z ∧ Same c v z :=
  lookup all h.choice h.source h.decoded

theorem allRows (i : Nat) (hi : i < 12548) :
    ∃ c s v z, RecordAt specs rows i c s v ∧
      Block5.lookup Block5.paragraph i = some (six c,v) ∧ table (c.1,c.2.1) = v ∧
      lines[i]? = some z ∧ Same c v z ∧ Angular.Endpoints c ∧
      ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1 := by
  obtain ⟨c,s,v,h,src,e,ep,u⟩ := sourceRows i hi
  obtain ⟨z,hz,ok⟩ := record h
  exact ⟨c,s,v,z,h,src,e,hz,ok,ep,u⟩

#print axioms allRows
end Joint104.Base
