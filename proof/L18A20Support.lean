import L18A20Port

namespace L18Link19
open Joint104 Theory01 Theory01.Framing Theory01.Usage Theory01.Panel49
set_option maxRecDepth 65536

structure Support : Prop where
  support : ∀ i < 12548, ∃ c s v, RecordAt specs rows i c s v ∧
    Block5.lookup Block5.paragraph i = some (six c,v) ∧ table (c.1,c.2.1) = v ∧
    Base.Verified c v ∧ ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1

end L18Link19
