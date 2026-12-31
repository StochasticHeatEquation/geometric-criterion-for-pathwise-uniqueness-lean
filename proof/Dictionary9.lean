import Unified.R7.ExactGrid
import Unified.Theory02.Actual

noncomputable section
namespace L29Rows
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open Unified.Theory02 (Row evalRow mass gramRow)
open L29Moment L29Grid
open L29Moment (slope)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192


structure Angles where
  rows : List Entry
  pass : ∀ i, RationalPass (rows.get i).key (rows.get i).angle (rows.get i).eps
  same : ∀ i j, (rows.get i).angle.family = (rows.get j).angle.family →
    (rows.get i).key = (rows.get j).key ∧ (rows.get i).flag = (rows.get j).flag ∧
    ((rows.get i).angle.j = (rows.get j).angle.j → i = j)

inductive Indexed (D : Angles) (q p : ℝ) : (Row → ℝ) → Prop where
  | neg (i : Fin 19) : Indexed D q p (fun Y => -Y i)
  | c : Indexed D q p (fun Y => Y 6-Y 0)
  | rc : Indexed D q p (fun Y => Y 7-Y 1)
  | v : Indexed D q p (fun Y => Y 8-Y 1)
  | g : Indexed D q p (fun Y => Y 9-Y 0)
  | rg : Indexed D q p (fun Y => Y 10-Y 1)
  | tcap : Indexed D q p (fun Y => Y 11-2/exp 1*Y 0)
  | h : Indexed D q p (fun Y => Y 12-Y 1)
  | u : Indexed D q p (fun Y => Y 14-1/π*Y 0)
  | bq : Indexed D q p (fun Y => Y 13-Y 15)
  | rb : Indexed D q p (fun Y => Y 2-Y 13)
  | zg : Indexed D q p (fun Y => Y 16-Y 9)
  | zt : Indexed D q p (fun Y => 2*Y 16-Y 11)
  | zcap : Indexed D q p (fun Y => Y 16-Y 0/4)
  | g2 : Indexed D q p (fun Y => Y 17-Y 9+Y 16)
  | c2 : Indexed D q p (fun Y => Y 18-Y 6)
  | qcap : Indexed D q p (fun Y => Y 15-Y 1-Y 5/phiZero)
  | ut (x : ℝ) (hx : 0 < x) : Indexed D q p (fun Y => Y 14-x*Y 0+(1+log x)*Y 6)
  | tt (x : ℝ) (hx : 0 < x) : Indexed D q p (fun Y => Y 11-2*(x*Y 0-(1+log x)*Y 9))
  | mt (x : ℝ) (hx : 0 < x) : Indexed D q p (fun Y => 2*((1-log x)*Y 0-Y 9/x)-(Y 3+Y 4))
  | ct (x : ℝ) (hx : 0 < x) : Indexed D q p (fun Y => 2*x*Y 6-x^2*Y 0-Y 18)
  | gt (x : ℝ) (hx : 0 < x) : Indexed D q p (fun Y => 2*x*Y 9-x^2*Y 0-Y 17)
  | rt (x : ℝ) : Indexed D q p (fun Y => 2*x*Y 1-x^2*Y 0-Y 2)
  | variance (z : ℝ) (hz : 0 < z) : Indexed D q p (fun Y => 9/125*(3/z^2*Y 0-2*Y 5/z^3)-Y 3)
  | expT (z : ℝ) (hz : 0 < z) : Indexed D q p (fun Y => lam z*(Y 0-Y 9)-(coef z*(Y 3+Y 4)+Y 11)/2)
  | tail (R t : ℝ) (hr : 0 < R) (ht : 0 ≤ t) :
      Indexed D q p (fun Y => (2*t*(Y 0-zR R*Y 3)-t^2*Y 0)/CertAnalytic.tailNorm l R (zR R)-Y 6)
  | f1 (z : ℝ) (hz : 0 < z) :
      Indexed D q p (fun Y => Y 6-freq z*Y 5-(2*arctan (z/l)-freq z*z)/π*Y 0)
  | f2 (b x : ℝ) (hb : -1 ≤ b) (hx : 0 < x) (hs : 0 < mult b x) :
      Indexed D q p (fun Y => Y 14+b*Y 6-mult b x*Y 5-(2*(b*arctan x+x/(1+x^2))-mult b x*l*x)/π*Y 0)
  | gramD (a b : ℝ) : Indexed D q p (evalRow (gramRow 5 mass a b))
  | gramC (a b : ℝ) : Indexed D q p (evalRow (gramRow 6 (Unified.Theory02.kernel l) a b))
  | sq1 (x : ℝ) : Indexed D q p (fun Y => 2*x*Y 1-x^2*Y 9-Y 15)
  | sq2 (x : ℝ) : Indexed D q p (fun Y => Y 13+2*x*(Y 1-Y 12)-Y 16*x^2-Y 15)
  | sq3 (x : ℝ) : Indexed D q p (fun Y => Y 2+x^2*(Y 17+Y 16-Y 9)+2*x*(Y 12-Y 10)-Y 13)
  | sq4 (a t : ℝ) (ha : 0 < a) :
      Indexed D q p (fun Y => Y 2+2*t*(Y 7-Y 8)-t^2*(a*Y 6/2+(1/(2*a)-1)*Y 18)-Y 13)
  | sq5 (t y : ℝ) : Indexed D q p (fun Y => Y 2+2*(t*(Y 12-Y 10)-y*(Y 7-Y 8))-
      (t^2*(K*(Y 0-Y 6)+Y 17)+2*t*y*Y 9+y^2*Y 6)-Y 13)
  | sq6 (a s t : ℝ) : Indexed D q p (fun Y => 2*(s*Y 1+t*Y 12)-
      (s^2*Y 9+2*s*t*(Y 9-Y 16)+t^2*((1+2*a)*(Y 9-Y 16)-(2*a+a^2)*Y 9+a^2*Y 0))-Y 15)
  | logT (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Indexed D q p (fun Y => (base x+L29Moment.slope x*x)*(Y 0-Y 9)-L29Moment.slope x*Y 16-(Y 3+Y 4)/2)
  | heatT (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Indexed D q p (fun Y => Y 16-(1-x*(1-log x))*Y 9-x*Y 11/2)
  | signC (s t : ℝ) : Indexed D q p (fun Y => 2*s*(Y 7-t*Y 1)+2*t*Y 6-t^2*Y 0-Y 18-s^2*Y 2)
  | signG (s t : ℝ) : Indexed D q p (fun Y => 2*s*(Y 10-t*Y 1)+2*t*Y 9-t^2*Y 0-Y 17-s^2*Y 2)
  | plog (t z : ℝ) (ht : 0 < t) (hz : 0 < z) :
      Indexed D q p (fun Y => (1-log z-max (q*log t) (p*log t)/2)*Y 0-Y 1/z-
        ((1-q)*Y 4+max (1-q+q/t) (1-p+p/t)*Y 3)/2)
  | p1 (t : ℝ) (ht : 0 < t) (hf : finite t q p) :
      Indexed D q p (fun Y => phiZero*(t*Y 15-cost t q p*Y 1)-Y 5)
  | p2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hf : finite x q p) (hg : finite y q p) :
      Indexed D q p (fun Y => phiZero*(x*Y 13-cost x q p*Y 12+y*(Y 15-Y 13)-cost y q p*(Y 1-Y 12))-Y 5)
  | sharp (b : ℝ) (hb : 0 < b) : Indexed D q p (evalRow (energyRow b))
  | pert (b y u a : ℝ) (hb : 0 < b) (hy : 0 < y) (hy' : y < 1)
      (hu : 0 < u) (ha : 0 < a) (hs : linSlope p y ≤ 1) :
      Indexed D q p (evalRow (perturbRow b q p y u a))
  | angular (k : Key) (i j : Theory05.Table.Angle) (e f s : ℚ)
      (u v : Fin D.rows.length)
      (hu : (D.rows.get u).key = k) (he : (D.rows.get u).eps = e)
      (hf : (D.rows.get v).eps = f) (hi : (D.rows.get u).angle = i)
      (hj : (D.rows.get v).angle = j) (fam : i.family = j.family)
       (hi' : q = index i.j) (hj' : p = index j.j)
      (hs : 0 < (s:ℝ)) (hs' : q = 0 → N i ≤ (s:ℝ)) :
      Indexed D q p (fun Y => (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
        (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
        max (R7Shift.charge s (N i) q) (R7Shift.charge s (N j) p)*Y 0)

theorem indexed_rule {D q p F} (h : Indexed D q p F) : Rule q p F := by
  cases h with
  | neg i => exact .neg i
  | c  => exact .c 
  | rc  => exact .rc 
  | v  => exact .v 
  | g  => exact .g 
  | rg  => exact .rg 
  | tcap  => exact .tcap 
  | h  => exact .h 
  | u  => exact .u 
  | bq  => exact .bq 
  | rb  => exact .rb 
  | zg  => exact .zg 
  | zt  => exact .zt 
  | zcap  => exact .zcap 
  | g2  => exact .g2 
  | c2  => exact .c2 
  | qcap  => exact .qcap 
  | ut x hx => exact .ut x hx
  | tt x hx => exact .tt x hx
  | mt x hx => exact .mt x hx
  | ct x hx => exact .ct x hx
  | gt x hx => exact .gt x hx
  | rt x => exact .rt x
  | variance z hz => exact .variance z hz
  | expT z hz => exact .expT z hz
  | tail R t hr ht => exact .tail R t hr ht
  | f1 z hz => exact .f1 z hz
  | f2 b x hb hx hs => exact .f2 b x hb hx hs
  | gramD a b => exact .gramD a b
  | gramC a b => exact .gramC a b
  | sq1 x => exact .sq1 x
  | sq2 x => exact .sq2 x
  | sq3 x => exact .sq3 x
  | sq4 a t ha => exact .sq4 a t ha
  | sq5 t y => exact .sq5 t y
  | sq6 a s t => exact .sq6 a s t
  | logT x hx hx' => exact .logT x hx hx'
  | heatT x hx hx' => exact .heatT x hx hx'
  | signC s t => exact .signC s t
  | signG s t => exact .signG s t
  | plog t z ht hz => exact .plog t z ht hz
  | p1 t ht hf => exact .p1 t ht hf
  | p2 x y hx hy hf hg => exact .p2 x y hx hy hf hg
  | sharp b hb => exact .sharp b hb
  | pert b y u a hb hy hy' hu ha hs => exact .pert b y u a hb hy hy' hu ha hs

  | angular k i j e f s u v hu he hf hi hj fam hq hp hs hz =>
    have eq := (D.same u v (by rw [hi,hj]; exact fam)).1
    have l := pass_of_rational (D.pass u)
    have r := pass_of_rational (D.pass v)
    rw [hu,hi,he] at l
    rw [← eq,hu,hj,hf] at r
    exact .angular k i j e f s l r hq hp hs hz

open Unified.Theory07.Grid.Fixed
def IndexedRow (D : Angles) (q p : ℝ) (a : IntegerRow) : Prop :=
  (∀ i, a i = 0) ∨
    ∃ (F : Row → ℝ) (I : Fin 19 → Interval), Indexed D q p F ∧
      (∀ i, Trace (I i) (expand F i)) ∧ ExactLines a I

theorem to_exact {D q p a} (h : IndexedRow D q p a) : ExactRow q p a := by
  rcases h with z | ⟨F,I,r,t,c⟩
  · exact .inl z
  exact .inr ⟨F,I,indexed_rule r,t,c⟩
#print axioms to_exact
end L29Rows
