import OldAngleEvidenceConditional
import OldAngleRow

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open GuardBridge Classical
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open L29Moment L29Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Exact old positional Raw.relate converted to the real semantic
endpoint at that very raw key, angle numerators/denominators and epsilon. -/
theorem endpoint_raw (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity)
    {r : Joint104.Raw.Input} {x : Joint104.Angular.Entry}
    {g : Joint104.Angular.Family} {e : Joint104.Literal.Angular.Extent}
    {f : ℕ → ℕ} (hr : Joint104.Raw.relate r x) (h : Actual.Evidence x g e f) :
    R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
      (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
      (N (Actual.rawAngle r)) (Actual.rawEpsilon r) := by
  have he := Evidence.endpoint upper eval h
  have hj := congrArg Theory05.Table.Angle.j (Actual.angle_eq hr)
  change x.out.j = (Actual.rawAngle r).j at hj
  rw [Actual.key_eq hr h.family,Actual.angle_eq hr,Actual.epsilon_eq hr,hj] at he
  exact he

/-- Reuse the actual original cached positional endpoint statement for all
2426 entries, keeping the same raw input, exact old entry and exact extent. -/
theorem endpoints_at_position (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity)
    (i : ℕ) (hi : i < 2426) :
    ∃ r x e g f, Joint104.Raw.inputs[i]? = some r ∧
      Joint104.Angular.entries[i]? = some x ∧
      Joint104.Literal.Angular.bounds[i]? = some e ∧
      Joint104.Raw.relate r x ∧ Joint104.Literal.AngularCompletion.Evaluated x e ∧
      Actual.Evidence x g e f ∧
      R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
        (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
        (N (Actual.rawAngle r)) (Actual.rawEpsilon r) := by
  obtain ⟨r,x,e,g,f,hr,hx,he,hrel,heval,h⟩ := Actual.at_position i hi
  exact ⟨r,x,e,g,f,hr,hx,he,hrel,heval,h,endpoint_raw upper eval hrel h⟩

theorem endpoint_at_key (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity)
    {x : Joint104.Angular.Entry} {k : Theory01.Usage.Pair}
    (a : Joint104.Angular.AtKey k x) :
    ∃ i : ℕ, ∃ r e g f, Joint104.Raw.inputs[i]? = some r ∧
      Joint104.Angular.entries[i]? = some x ∧
      Joint104.Literal.Angular.bounds[i]? = some e ∧
      Joint104.Raw.relate r x ∧ Joint104.Literal.AngularCompletion.Evaluated x e ∧
      Actual.Evidence x g e f ∧
      R7Shift.Endpoint (Actual.rawKey r).a (Actual.rawKey r).B (Actual.rawKey r).l
        (Actual.rawKey r).b (Actual.rawKey r).w (index (Actual.rawAngle r).j)
        (N (Actual.rawAngle r)) (Actual.rawEpsilon r) := by
  obtain ⟨i,r,e,g,f,hr,hx,he,hrel,heval,h⟩ := Actual.at_key a
  exact ⟨i,r,e,g,f,hr,hx,he,hrel,heval,h,endpoint_raw upper eval hrel h⟩

/-- Two original raw records of one old family have identical five actual
parameters, obtained from Raw.relate and the same family object. -/
theorem raw_same_key {r s : Joint104.Raw.Input} {x y : Joint104.Angular.Entry}
    {g : Joint104.Angular.Family} {ex ey : Joint104.Literal.Angular.Extent}
    {f h : ℕ → ℕ} (hr : Joint104.Raw.relate r x) (hs : Joint104.Raw.relate s y)
    (hx : Actual.Evidence x g ex f) (hy : Actual.Evidence y g ey h) :
    Actual.rawKey r = Actual.rawKey s :=
  (Actual.key_eq hr hx.family).symm.trans (Actual.key_eq hs hy.family)

/-- Exactly the original angular support row at a left and right raw
endpoint of the same actual family. It consumes the same old record
evidence and no reselected N/epsilon or key. -/
theorem row_of_raw_pair (upper : AC.UpperSeriesIdentity) (eval : EvalIdentity)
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
        (R7Shift.charge scale (N (Actual.rawAngle s)) (index (Actual.rawAngle s).j))*Y 0 ≤ 0 := by
  have hkey := Actual.key_eq hr hx.family
  have hb : 0 ≤ (Actual.rawKey r).bare.b := by
    simpa only [hkey] using hx.converted.admissible.b
  have hb' : (Actual.rawKey r).bare.b < 1 := by
    simpa only [hkey] using hx.converted.admissible.b'
  have hw : -1 < ((Actual.rawKey r).w:ℝ) := by
    simpa only [hkey] using hx.converted.admissible.w
  have hL : 0 < (Actual.rawKey r).bare.lam := by
    simpa only [hkey] using hx.converted.admissible.l
  have er := endpoint_raw upper eval hr hx
  have es := endpoint_raw upper eval hs hy
  rw [←raw_same_key hr hs hx hy] at es
  exact L29Rows.OldAngleSemantic.row_of_endpoints hn hm hq hl hu hp hp' hb hb' hw hL er es hS hS'

#print axioms endpoint_raw
#print axioms endpoints_at_position
#print axioms endpoint_at_key
#print axioms raw_same_key
#print axioms row_of_raw_pair
end L29Grid.OldAngleSemantic.OldCacheLift
