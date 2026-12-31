import L18A20Scope
import L18A20Identity

namespace L18Link19

theorem apply_acceptance (a : Joint104.Acceptance) : Application := by
  intro Inputs goal use p
  exact use (extract a) (get_support a) (narrow (get_controls a)) p

theorem apply104 : Application := apply_acceptance Joint104.joint104

#print axioms apply_acceptance
#print axioms apply104
end L18Link19
