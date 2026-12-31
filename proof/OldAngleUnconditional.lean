import OldAngleRawEndpoint
import OldAngleEvalIdentity
import OldUpperNamedFinal

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open GuardBridge Classical
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open L29Moment L29Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Both exact old source identities have now been separately proved by
new-only adapters importing the immutable old cached expressions. No
additional mathematical or finite numerical premise is necessary. -/
theorem actual_old_endpoint
    {r : Joint104.Raw.Input} {x : Joint104.Angular.Entry}
    {g : Joint104.Angular.Family} {e : Joint104.Literal.Angular.Extent}
    {f : ℕ → ℕ} (hr : Joint104.Raw.relate r x) (h : Actual.Evidence x g e f) :
    R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
      (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
      (N (Actual.rawAngle r)) (Actual.rawEpsilon r) :=
  endpoint_raw UpperNamed.upperIdentity actual_eval_identity hr h

/-- Original actual old 2426-position angular dictionary, with exact same
old raw input, entry and extent, directly supplies the real endpoints. -/
theorem actual_endpoints_at_position (i : ℕ) (hi : i < 2426) :
    ∃ r x e g f, Joint104.Raw.inputs[i]? = some r ∧
      Joint104.Angular.entries[i]? = some x ∧
      Joint104.Literal.Angular.bounds[i]? = some e ∧
      Joint104.Raw.relate r x ∧ Joint104.Literal.AngularCompletion.Evaluated x e ∧
      Actual.Evidence x g e f ∧
      R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
        (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
        (N (Actual.rawAngle r)) (Actual.rawEpsilon r) :=
  endpoints_at_position UpperNamed.upperIdentity actual_eval_identity i hi

theorem actual_endpoint_at_key {x : Joint104.Angular.Entry} {k : Theory01.Usage.Pair}
    (a : Joint104.Angular.AtKey k x) :
    ∃ i : ℕ, ∃ r e g f, Joint104.Raw.inputs[i]? = some r ∧
      Joint104.Angular.entries[i]? = some x ∧
      Joint104.Literal.Angular.bounds[i]? = some e ∧
      Joint104.Raw.relate r x ∧ Joint104.Literal.AngularCompletion.Evaluated x e ∧
      Actual.Evidence x g e f ∧
      R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
        (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
        (N (Actual.rawAngle r)) (Actual.rawEpsilon r) :=
  endpoint_at_key UpperNamed.upperIdentity actual_eval_identity a

/-- Actual angular row for the original same-family pair, no new spectral
or arithmetic assumption. Real density, scale and exponent range are
precisely the original row hypotheses. -/
theorem actual_row_of_raw_pair
    {r s : Joint104.Raw.Input} {x y : Joint104.Angular.Entry}
    {g : Joint104.Angular.Family} {ex ey : Joint104.Literal.Angular.Extent}
    {f h : ℕ → ℕ} (hr : Joint104.Raw.relate r x) (hs : Joint104.Raw.relate s y)
    (hx : Actual.Evidence x g ex f) (hy : Actual.Evidence y g ey h)
    {n : ℝ → ℝ} {β : ℝ} (hn : Density n) (hm : Integrable fun t => n t*t^2)
    (hq : 0 ≤ index (Actual.rawAngle r).j) (hl : index (Actual.rawAngle r).j ≤ β)
    (hu : β ≤ index (Actual.rawAngle s).j)
    (hp : index (Actual.rawAngle s).j ≤ 1/2)
    (hp' : 0 < index (Actual.rawAngle s).j)
    {scale : ℚ} (hS : 0 < (scale:ℝ))
    (hS' : index (Actual.rawAngle r).j = 0 → N (Actual.rawAngle r) ≤ (scale:ℝ)) :
    let k := Actual.rawKey r
    let Y := Unified.Theory07.Grid.actualY n β
    (1-max (Actual.rawEpsilon r:ℝ) (Actual.rawEpsilon s:ℝ))*Y 0-
      (k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+(k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-
      (scale:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
      max (R7Shift.charge scale (N (Actual.rawAngle r)) (index (Actual.rawAngle r).j))
        (R7Shift.charge scale (N (Actual.rawAngle s)) (index (Actual.rawAngle s).j))*Y 0 ≤ 0 :=
  row_of_raw_pair UpperNamed.upperIdentity actual_eval_identity hr hs hx hy hn hm hq hl hu hp hp' hS hS'

#print axioms actual_old_endpoint
#print axioms actual_endpoints_at_position
#print axioms actual_endpoint_at_key
#print axioms actual_row_of_raw_pair
end L29Grid.OldAngleSemantic.OldCacheLift
