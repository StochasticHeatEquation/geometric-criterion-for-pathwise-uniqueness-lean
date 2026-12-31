import L18A20Mix
import L18A20Address

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
open MeasureTheory SHEUnified.Group24
open CertTree CertConversion CertLiteral SHEUnified.R1
open Unified.Theory07 (Density)
open L29Dual (P Valid)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


namespace Direct

structure Producers (a : Evidence) where
  table : SHEUnified.R1.MatrixPass tab
  columns : RowInputs
  localBox : ∀ i : Fin 35, CertDisc.LocalBox (box i)
  control : ∀ i, ScalarRecord i.val (decodedBox a i) →
    Old104Semantic.ScalarRootTests (localBox i) tab (treeFor (decodedBox a i))

theorem semantic_replay (a : Evidence) (S : Support) (g : Producers a) (i : Fin 35)
    {x β : ℝ} (h : CertSign.InBox (box i) x β) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    V19Row.packedPanels (R7Support.vec n β) (treeFor (decodedBox a i)) := by
  have valid := baseValid a S g.columns i hn hm (β := β)
    (by unfold L29Rows.bottom; linarith [h.2.2.1])
    (by unfold L29Rows.top; linarith [h.2.2.2])
  exact fun q => actualReplay a (in_payload a i) valid
    (addresses (a.streams _ (in_payload a i)) q)

theorem semantic_local_tests (a : Evidence) (S : Support) (C : ScalarControls) (g : Producers a) (i : Fin 35)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    ∀ k < (decodedBox a i).panels.length, ∀ t, UnitPt t →
      mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v →
      LocalTests (R7Support.vec n β) (P (box i) x β v) t x β
        (g.localBox i).U.lo (g.localBox i).U.hi (g.localBox i).V.lo (g.localBox i).V.hi := by
  rw [a.dimensions.2.2 _ (in_payload a i)]
  exact oldTests (g.localBox i) g.table (g.control i (C.controls _ _ (decoded_at a i)))
    h (semantic_replay a S g i h hn hm)

theorem original_dual (a : Evidence) (S : Support) (C : ScalarControls) (g : Producers a) : L29Shape.DualStatement := by
  intro i x β v h hp hv n hn hm
  exact pointwise (g.localBox i) g.table (g.control i (C.controls _ _ (decoded_at a i)))
    h hp hv hn hm (semantic_replay a S g i h hn hm)

theorem original_shape (a : Evidence) (S : Support) (C : ScalarControls) (g : Producers a) {α j : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2)
    (hk : Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j))) (hk' : (3-α)/(2*(α-j)) < 1) :
    L29Shape.ShapeStatement α j :=
  L29Shape.certificate_shape (original_dual a S C g) ha hu hj hj' hk hk'

theorem cert_drift (a : Evidence) (S : Support) (C : ScalarControls) (g : Producers a) (P : Gen.Par) :
    L18Finite.Conclusion P := downstream19 (original_dual a S C g) P

theorem old_package (a : Evidence) (S : Support) (C : ScalarControls) (g : Producers a) :
    L29Shape.DualStatement ∧
    (∀ α j : ℝ, 1 < α → α ≤ 2 → 1 ≤ j → j < 3*(α-1)/2 →
      Real.sqrt (3/2)-1/2 ≤ (3-α)/(2*(α-j)) → (3-α)/(2*(α-j)) < 1 →
      L29Shape.ShapeStatement α j) ∧ (∀ P : Gen.Par, L18Finite.Conclusion P) :=
  ⟨original_dual a S C g,fun _ _ => original_shape a S C g,cert_drift a S C g⟩

#print axioms semantic_replay
#print axioms semantic_local_tests
#print axioms original_dual
#print axioms original_shape
#print axioms cert_drift
#print axioms old_package
end Direct
end L18Link19
end
