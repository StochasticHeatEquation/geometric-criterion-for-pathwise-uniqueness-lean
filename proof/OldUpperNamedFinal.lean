import OldUpperNamedLiteral
import OldUpperNamedRec
noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift.UpperNamed
theorem upperIdentity : AC.UpperSeriesIdentity := by
  intro y
  exact (literal_eq_named y).trans (stage42_exact y)
#print axioms upperIdentity
end L29Grid.OldAngleSemantic.OldCacheLift.UpperNamed
