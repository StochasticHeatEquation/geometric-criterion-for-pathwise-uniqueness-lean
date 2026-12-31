import L18A21Boxes
import L18A21Positive

namespace L18Link19

theorem narrow_application : Application :=
  fun _ _ f => f streams_direct support_direct controls_direct

theorem full_consumer (g : Direct.Producers streams_direct) : EndGoal :=
  finish_apply narrow_application g

#print axioms narrow_application
#print axioms full_consumer
end L18Link19
