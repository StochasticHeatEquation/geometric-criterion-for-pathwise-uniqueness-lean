import Project18

/- The only premise is the simultaneous finite record of the instance lemma.
   Neither the strict signs at 3,4 nor an independent dual or shape bound
   is an input to original_shape. -/
namespace L18Finite

theorem original_shape (record : Nonempty JointRecord) {α j : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    L29Shape.ShapeStatement α j :=
  L29Shape.certificate_shape (original_dual record) ha hu hj hj' hk hk'

theorem shape_of_instance (record : Nonempty L29Dual.JointRecord) {α j : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    L29Shape.ShapeStatement α j :=
  original_shape (record.map ofJoint) ha hu hj hj' hk hk'

end L18Finite
