import Unified.Theory01.Page00

namespace Theory01.Framing
open Theory01.Panel49
set_option maxRecDepth 40000
set_option maxHeartbeats 90000000

theorem initial : Aligned choices rawRows 794 9504 43270 := by
  refine ⟨lengths.2.1, lengths.2.2, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem seam : Aligned (choices ++ Page00.specs) (rawRows ++ Page00.rows) 1306 15428 70241 :=
  join initial Page00.checked

#print axioms seam
end Theory01.Framing
