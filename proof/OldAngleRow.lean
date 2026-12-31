import OldAngleSemantic
import Unified.R7.Catalogue

noncomputable section
namespace L29Rows.OldAngleSemantic
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open Unified.Theory02 (Row evalRow mass gramRow)
open L29Moment L29Grid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Exact angular-row inequality of L29Rows.Rule.angular/valid, driven by
the actual real endpoints. Same parameters, N, epsilon, and original row,
without demanding the later canonical fixed-point arithmetic. -/
theorem row_of_endpoints {n : ℝ → ℝ} {β : ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2))
    {k : Key} {i j : Theory05.Table.Angle} {e f s : ℚ}
    (hq : 0 ≤ index i.j) (hl : index i.j ≤ β)
    (hu : β ≤ index j.j) (hp : index j.j ≤ 1/2) (hp' : 0 < index j.j)
    (hb : 0 ≤ k.bare.b) (hb' : k.bare.b < 1)
    (hw : -1 < (k.w:ℝ)) (hL : 0 < k.bare.lam)
    (hi : R7Shift.Endpoint k.a k.B k.l k.b k.w (index i.j) (N i) e)
    (hj : R7Shift.Endpoint k.a k.B k.l k.b k.w (index j.j) (N j) f)
    (hS : 0 < (s:ℝ)) (hS' : index i.j = 0 → N i ≤ (s:ℝ)) :
    let Y := actualY n β
    (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
      (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
      max (R7Shift.charge s (N i) (index i.j))
        (R7Shift.charge s (N j) (index j.j))*Y 0 ≤ 0 := by
  let Y := actualY n β
  change (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
      (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
      max (R7Shift.charge s (N i) (index i.j))
        (R7Shift.charge s (N j) (index j.j))*Y 0 ≤ 0
  have h0 : Y 0 = 1 := rfl
  have he : Y 3+Y 4 = m n := sub_add_cancel _ _
  have h := R7Shift.cert_shift hn hm hq hl hu hp hp' hb hb' hw hL hi hj hS hS'
  rw [h0,he]
  unfold R7Shift.lhs R7Shift.tilt at h
  dsimp only [Key.bare] at h
  change (1-max (e:ℝ) (f:ℝ))*1-(k.l:ℝ)*(avg n (fun t => t^2)-(k.b:ℝ)*(avg n id)^2)+
      (k.a:ℝ)*avg n gauss+(k.B:ℝ)*avg n (fun t => t^2*gauss t)-
      (s:ℝ)*(avg n (zeta phiZero β n)+(k.w:ℝ)*avg n (fun t => zeta phiZero β n t*gauss t))-
      max (R7Shift.charge s (N i) (index i.j)) (R7Shift.charge s (N j) (index j.j))*1 ≤ 0
  linarith only [h]

/-- Same old samples supply both angular endpoint inputs, with no additional
conditions besides the original row ordering, density, and positive scale. -/
theorem row_of_old_samples {n : ℝ → ℝ} {β : ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2))
    {k : Key} {i j : Theory05.Table.Angle} {e f s : ℚ}
    (hq : 0 ≤ index i.j) (hl : index i.j ≤ β)
    (hu : β ≤ index j.j) (hp : index j.j ≤ 1/2) (hp' : 0 < index j.j)
    (hi : L29Grid.OldAngleSemantic.Witness k i e)
    (hj : L29Grid.OldAngleSemantic.Witness k j f)
    (hS : 0 < (s:ℝ)) (hS' : index i.j = 0 → N i ≤ (s:ℝ)) :
    let Y := actualY n β
    (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
      (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
      max (R7Shift.charge s (N i) (index i.j))
        (R7Shift.charge s (N j) (index j.j))*Y 0 ≤ 0 :=
  row_of_endpoints hn hm hq hl hu hp hp' hi.b hi.b' hi.w hi.l
    (L29Grid.OldAngleSemantic.endpoint_of_old_samples hi)
    (L29Grid.OldAngleSemantic.endpoint_of_old_samples hj) hS hS'

#print axioms row_of_endpoints
#print axioms row_of_old_samples
end L29Rows.OldAngleSemantic
