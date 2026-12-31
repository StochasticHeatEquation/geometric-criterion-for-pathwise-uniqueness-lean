import L18A22Finite
import L18A22Matrix
import L18A27Power
import CatalogRestActual

namespace L18Link19.Delivery
open SHEUnified.R1
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

theorem all_rows : Direct.CatalogRest :=
  Direct.catalog_rest_actual

theorem historical_full : Full :=
  at_exact_rule (from_acceptance (fun b => consume_power_energy b (Direct.exact_two.mp all_rows)))

theorem historical_matrix : MatrixPass V19Receipt.table := historical_full.matrix
theorem historical_panels : ∀ i q, JointPanel i q := historical_full.panel
open CertPaper CertOrdered CertAmp CertTree CertConversion CertBoxes in
theorem panels_on_projected_record (i : Fin 35) (q : Panels) :
    let a := L18Link19.extract Joint104.joint104
    let d := decodedBox a i
    Direct.actualPanel d q (treeFor d q) ∧
    Nonempty (L29Dual.Contents (bands19 a) (base d) (treeFor d q)) ∧
    ∃ T, ComesFrom (origin i) q T ∧
      check ((localBox21 i).U.n-1) ((localBox21 i).V.n-1) T (treeFor d q) ∧
      majorant i q T :=
  historical_full.panel i q

theorem historical_local : ∀ i, LocalAt i := historical_full.tests
theorem original_dual : L29Shape.DualStatement := historical_full.conclusion.1

theorem original_shape (α j : ℝ) (ha : 1 < α) (hu : α ≤ 2)
    (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j)))
    (hk' : (3-α)/(2*(α-j)) < 1) : L29Shape.ShapeStatement α j :=
  historical_full.conclusion.2.1 α j ha hu hj hj' hk hk'

theorem cert_drift (P : Gen.Par) : L18Finite.Conclusion P :=
  historical_full.conclusion.2.2 P

#print historical_full
#print panels_on_projected_record
#print at_exact_rule
#print from_acceptance
#print actual_choice
#print selected_application
#print L18Link19.apply104
#print apply_acceptance
#print L18Link19.extract
#print get_support
#print get_controls
#print V19Receipt.matrix_of_acceptance
#print all_rows
#print Direct.catalog_rest_actual
#print Direct.exact_two
#print consume_power_energy
#print consume_catalog
#print finish
#print recover
#print Direct.old_package
#print Full
#print JointPanel
#print LocalAt
#print L29Shape.DualStatement
#print L29Shape.ShapeStatement
#print L18Finite.Conclusion
#check @historical_full
#check @original_dual
#check @original_shape
#check @cert_drift
#print axioms all_rows
#print axioms historical_full
#print axioms historical_matrix
#print axioms historical_panels
#print axioms panels_on_projected_record
#print axioms historical_local
#print axioms original_dual
#print axioms original_shape
#print axioms cert_drift
end L18Link19.Delivery
