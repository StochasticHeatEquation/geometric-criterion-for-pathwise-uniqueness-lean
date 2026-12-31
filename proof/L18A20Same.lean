import L18A20Groups
import Old104ConcreteControl

namespace L18Link19
theorem same_packet (l : Joint104.Literal.Lanes.Leaf) :
    literalPacket l = Old104Adapter.packet l := by
  funext k x y c
  unfold literalPacket Old104Adapter.packet
  rw [show 15 * (2*x.val+y.val) + c.val = 30*x.val+15*y.val+c.val by omega]

#print axioms same_packet
end L18Link19
