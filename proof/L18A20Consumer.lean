import L18A20DataPort
import L18A20Conclusion

noncomputable section
namespace L18Link19
open CertPaper CertOrdered CertAmp CertTree CertConversion SHEUnified.R1

def EndGoal : Prop :=
  L29Shape.DualStatement ∧
    (∀ α j : ℝ, 1 < α → α ≤ 2 → 1 ≤ j → j < 3*(α-1)/2 →
      Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j)) → (3-α)/(2*(α-j)) < 1 →
      L29Shape.ShapeStatement α j) ∧ (∀ P : Gen.Par, L18Finite.Conclusion P)

theorem consumer (d : DataSet) : Direct.Producers d.1 → EndGoal :=
  Direct.old_package d.1 d.2.1 d.2.2

theorem stream_consumer (d : DataSet) (i : Fin 35) (q : Panels) :
    Nonempty (L29Dual.Contents (bands19 d.1) (base (decodedBox d.1 i))
      (treeFor (decodedBox d.1 i) q)) :=
  literal_contents d.1 (in_payload d.1 i) q

#print axioms consumer
#print axioms stream_consumer
end L18Link19
end
