import L18A21Boxes
import OldAngleEvalIdentity
import OldAngleEvidenceConditional

noncomputable section
namespace L18Link19.Direct
open Joint104 Theory01.Usage Theory01.Framing
open Theory01.Panel49 (ChoiceWords)
open CertBoxes
open Unified.Theory02 (evalRow)
open L29Grid.OldAngleSemantic
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem endpoint_from_legacy (u : AC.UpperSeriesIdentity) (address : Pair) (x : Angular.Entry)
    (h : Base.OperandAt address x) : atEndpoint x := by
  obtain ⟨_,i,r,e,_,_,_,_,eval⟩ := h
  obtain ⟨g,f,a⟩ := GuardBridge.Actual.of_evaluated eval
  have exactEndpoint := L29Grid.OldAngleSemantic.OldCacheLift.Evidence.endpoint u actual_eval_identity a
  unfold atEndpoint
  simp only [converted,key,a.family]
  exact exactEndpoint

def PlainRows : Prop := ∀ (i : Fin 35) (c : ChoiceWords), c ∈ specs → c.1 = (box i).id →
    Angular.Endpoints c → (Base.spec c).family = -1 →
    ∀ f, Base.plain (Base.spec c) = some f →
      ∃ (a : Unified.Theory02.Row) (F : Unified.Theory02.Row → ℝ),
        L29Rows.Rule (L29Rows.bottom i) (L29Rows.top i) F ∧
        (∀ Y, evalRow a Y = F Y) ∧ (∀ j : Fin 19, (f j.val:ℝ)/2^224 ≤ a j)

def TangentRows : Prop := ∀ (i : Fin 35) (c : ChoiceWords), c ∈ specs → c.1 = (box i).id →
    Angular.Endpoints c →
    let spec := Base.spec c
    spec.family ≠ -1 →
    ∀ l u x y g r cs p, Angular.edges[spec.box]? = some (some (l,u)) →
      Base.OperandAt (l,spec.family.toNat) x → Base.OperandAt (u,spec.family.toNat) y →
      Angular.family spec.family.toNat = some g → Angular.Allowed x g → Angular.Allowed y g →
      Shift.evaluate l u g (Shift.bound x) (Shift.bound y) r = some cs →
      cs[spec.choice]? = some p →
      tangentCoefficients i x y (fun j => (Shift.column g (Shift.bound x) (Shift.bound y) p j).lo)

theorem rows_from_legacy (u : AC.UpperSeriesIdentity)
    (plain : PlainRows) (shift : TangentRows) : RowInputs :=
  ⟨endpoint_from_legacy u,plain,shift⟩

#print axioms endpoint_from_legacy
#print axioms rows_from_legacy
end L18Link19.Direct
end
