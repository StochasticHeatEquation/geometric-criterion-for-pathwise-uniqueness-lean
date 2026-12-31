import Unified.Theory01.Seam
import Unified.Theory01.Page01
import Unified.Theory01.Page02
import Unified.Theory01.Page03
import Unified.Theory01.Page04
import Unified.Theory01.Page05
import Unified.Theory01.Page06
import Unified.Theory01.Page07
import Unified.Theory01.Page08
import Unified.Theory01.Page09
import Unified.Theory01.Page10
import Unified.Theory01.Page11
import Unified.Theory01.Page12
import Unified.Theory01.Page13
import Unified.Theory01.Page14
import Unified.Theory01.Page15
import Unified.Theory01.Page16
import Unified.Theory01.Page17
import Unified.Theory01.Page18
import Unified.Theory01.Page19
import Unified.Theory01.Page20
import Unified.Theory01.Page21
import Unified.Theory01.Page22

namespace Theory01.Framing
open Panel49

def remainingSpecs := ((((Page00.specs ++ Page01.specs) ++ (Page02.specs ++ (Page03.specs ++ Page04.specs))) ++ ((Page05.specs ++ (Page06.specs ++ Page07.specs)) ++ (Page08.specs ++ (Page09.specs ++ Page10.specs)))) ++ (((Page11.specs ++ (Page12.specs ++ Page13.specs)) ++ (Page14.specs ++ (Page15.specs ++ Page16.specs))) ++ ((Page17.specs ++ (Page18.specs ++ Page19.specs)) ++ (Page20.specs ++ (Page21.specs ++ Page22.specs)))))
def remainingRows := ((((Page00.rows ++ Page01.rows) ++ (Page02.rows ++ (Page03.rows ++ Page04.rows))) ++ ((Page05.rows ++ (Page06.rows ++ Page07.rows)) ++ (Page08.rows ++ (Page09.rows ++ Page10.rows)))) ++ (((Page11.rows ++ (Page12.rows ++ Page13.rows)) ++ (Page14.rows ++ (Page15.rows ++ Page16.rows))) ++ ((Page17.rows ++ (Page18.rows ++ Page19.rows)) ++ (Page20.rows ++ (Page21.rows ++ Page22.rows)))))
def specs := choices ++ remainingSpecs
def rows := rawRows ++ remainingRows

theorem remaining : Aligned remainingSpecs remainingRows 11754 135116 612999 :=
  (join (join (join (join Page00.checked Page01.checked) (join Page02.checked (join Page03.checked Page04.checked))) (join (join Page05.checked (join Page06.checked Page07.checked)) (join Page08.checked (join Page09.checked Page10.checked)))) (join (join (join Page11.checked (join Page12.checked Page13.checked)) (join Page14.checked (join Page15.checked Page16.checked))) (join (join Page17.checked (join Page18.checked Page19.checked)) (join Page20.checked (join Page21.checked Page22.checked)))))

theorem complete : Aligned specs rows 12548 144620 656269 :=
  join initial remaining

#print axioms complete
end Theory01.Framing
