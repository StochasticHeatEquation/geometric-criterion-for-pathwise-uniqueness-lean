import Unified.R7.RowFacts
import Unified.Theory02.Actual

noncomputable section
namespace L29Rows
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
open Unified.Theory02 (Row evalRow mass gramRow)
open L29Moment L29Grid
open L29Moment (slope)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def freq (z : ℝ) := 2*l/(l^2+z^2)
def mult (b x : ℝ) := 2*(1+b+(b-1)*x^2)/(l*(1+x^2)^2)

-- Allow arbitrary signed parameters. Negating x, t or (t,y) supplies the other sign.
inductive Rule (q p : ℝ) : (Row → ℝ) → Prop where
  | neg (i : Fin 19) : Rule q p (fun Y => -Y i)
  | c : Rule q p (fun Y => Y 6-Y 0)
  | rc : Rule q p (fun Y => Y 7-Y 1)
  | v : Rule q p (fun Y => Y 8-Y 1)
  | g : Rule q p (fun Y => Y 9-Y 0)
  | rg : Rule q p (fun Y => Y 10-Y 1)
  | tcap : Rule q p (fun Y => Y 11-2/exp 1*Y 0)
  | h : Rule q p (fun Y => Y 12-Y 1)
  | u : Rule q p (fun Y => Y 14-1/π*Y 0)
  | bq : Rule q p (fun Y => Y 13-Y 15)
  | rb : Rule q p (fun Y => Y 2-Y 13)
  | zg : Rule q p (fun Y => Y 16-Y 9)
  | zt : Rule q p (fun Y => 2*Y 16-Y 11)
  | zcap : Rule q p (fun Y => Y 16-Y 0/4)
  | g2 : Rule q p (fun Y => Y 17-Y 9+Y 16)
  | c2 : Rule q p (fun Y => Y 18-Y 6)
  | qcap : Rule q p (fun Y => Y 15-Y 1-Y 5/phiZero)
  | ut (x : ℝ) (hx : 0 < x) : Rule q p (fun Y => Y 14-x*Y 0+(1+log x)*Y 6)
  | tt (x : ℝ) (hx : 0 < x) : Rule q p (fun Y => Y 11-2*(x*Y 0-(1+log x)*Y 9))
  | mt (x : ℝ) (hx : 0 < x) : Rule q p (fun Y => 2*((1-log x)*Y 0-Y 9/x)-(Y 3+Y 4))
  | ct (x : ℝ) (hx : 0 < x) : Rule q p (fun Y => 2*x*Y 6-x^2*Y 0-Y 18)
  | gt (x : ℝ) (hx : 0 < x) : Rule q p (fun Y => 2*x*Y 9-x^2*Y 0-Y 17)
  | rt (x : ℝ) : Rule q p (fun Y => 2*x*Y 1-x^2*Y 0-Y 2)
  | variance (z : ℝ) (hz : 0 < z) : Rule q p (fun Y => 9/125*(3/z^2*Y 0-2*Y 5/z^3)-Y 3)
  | expT (z : ℝ) (hz : 0 < z) : Rule q p (fun Y => lam z*(Y 0-Y 9)-(coef z*(Y 3+Y 4)+Y 11)/2)
  | tail (R t : ℝ) (hr : 0 < R) (ht : 0 ≤ t) :
      Rule q p (fun Y => (2*t*(Y 0-zR R*Y 3)-t^2*Y 0)/CertAnalytic.tailNorm l R (zR R)-Y 6)
  | f1 (z : ℝ) (hz : 0 < z) :
      Rule q p (fun Y => Y 6-freq z*Y 5-(2*arctan (z/l)-freq z*z)/π*Y 0)
  | f2 (b x : ℝ) (hb : -1 ≤ b) (hx : 0 < x) (hs : 0 < mult b x) :
      Rule q p (fun Y => Y 14+b*Y 6-mult b x*Y 5-(2*(b*arctan x+x/(1+x^2))-mult b x*l*x)/π*Y 0)
  | gramD (a b : ℝ) : Rule q p (evalRow (gramRow 5 mass a b))
  | gramC (a b : ℝ) : Rule q p (evalRow (gramRow 6 (Unified.Theory02.kernel l) a b))
  | sq1 (x : ℝ) : Rule q p (fun Y => 2*x*Y 1-x^2*Y 9-Y 15)
  | sq2 (x : ℝ) : Rule q p (fun Y => Y 13+2*x*(Y 1-Y 12)-Y 16*x^2-Y 15)
  | sq3 (x : ℝ) : Rule q p (fun Y => Y 2+x^2*(Y 17+Y 16-Y 9)+2*x*(Y 12-Y 10)-Y 13)
  | sq4 (a t : ℝ) (ha : 0 < a) :
      Rule q p (fun Y => Y 2+2*t*(Y 7-Y 8)-t^2*(a*Y 6/2+(1/(2*a)-1)*Y 18)-Y 13)
  | sq5 (t y : ℝ) : Rule q p (fun Y => Y 2+2*(t*(Y 12-Y 10)-y*(Y 7-Y 8))-
      (t^2*(K*(Y 0-Y 6)+Y 17)+2*t*y*Y 9+y^2*Y 6)-Y 13)
  | sq6 (a s t : ℝ) : Rule q p (fun Y => 2*(s*Y 1+t*Y 12)-
      (s^2*Y 9+2*s*t*(Y 9-Y 16)+t^2*((1+2*a)*(Y 9-Y 16)-(2*a+a^2)*Y 9+a^2*Y 0))-Y 15)
  | logT (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Rule q p (fun Y => (base x+L29Moment.slope x*x)*(Y 0-Y 9)-L29Moment.slope x*Y 16-(Y 3+Y 4)/2)
  | heatT (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Rule q p (fun Y => Y 16-(1-x*(1-log x))*Y 9-x*Y 11/2)
  | signC (s t : ℝ) : Rule q p (fun Y => 2*s*(Y 7-t*Y 1)+2*t*Y 6-t^2*Y 0-Y 18-s^2*Y 2)
  | signG (s t : ℝ) : Rule q p (fun Y => 2*s*(Y 10-t*Y 1)+2*t*Y 9-t^2*Y 0-Y 17-s^2*Y 2)
  | plog (t z : ℝ) (ht : 0 < t) (hz : 0 < z) :
      Rule q p (fun Y => (1-log z-max (q*log t) (p*log t)/2)*Y 0-Y 1/z-
        ((1-q)*Y 4+max (1-q+q/t) (1-p+p/t)*Y 3)/2)
  | p1 (t : ℝ) (ht : 0 < t) (hf : finite t q p) :
      Rule q p (fun Y => phiZero*(t*Y 15-cost t q p*Y 1)-Y 5)
  | p2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hf : finite x q p) (hg : finite y q p) :
      Rule q p (fun Y => phiZero*(x*Y 13-cost x q p*Y 12+y*(Y 15-Y 13)-cost y q p*(Y 1-Y 12))-Y 5)
  | sharp (b : ℝ) (hb : 0 < b) : Rule q p (evalRow (energyRow b))
  | pert (b y u a : ℝ) (hb : 0 < b) (hy : 0 < y) (hy' : y < 1)
      (hu : 0 < u) (ha : 0 < a) (hs : linSlope p y ≤ 1) :
      Rule q p (evalRow (perturbRow b q p y u a))
  | angular (k : Key) (i j : Theory05.Table.Angle) (e f s : ℚ)
      (hi : Pass k i e) (hj : Pass k j f) (hi' : q = index i.j) (hj' : p = index j.j)
      (hs : 0 < (s:ℝ)) (hs' : q = 0 → N i ≤ (s:ℝ)) :
      Rule q p (fun Y => (1-max (e:ℝ) (f:ℝ))*Y 0-(k.l:ℝ)*(Y 3+Y 4-(k.b:ℝ)*Y 4)+
        (k.a:ℝ)*Y 9+(k.B:ℝ)*Y 11-(s:ℝ)*(Y 1+(k.w:ℝ)*Y 12)-
        max (R7Shift.charge s (N i) q) (R7Shift.charge s (N j) p)*Y 0)

theorem valid {n : ℝ → ℝ} {q p β : ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) (hq : 0 ≤ q) (hl : q ≤ β)
    (hu : β ≤ p) (hp : p ≤ 1/2) (hp' : 0 < p)
    {F : Row → ℝ} (hr : Rule q p F) : F (actualY n β) ≤ 0 := by
  let Y := actualY n β
  change F Y ≤ 0
  have h0 : Y 0 = 1 := rfl
  have h2 : Y 2 = (Y 1)^2 := rfl
  have h7 : Y 7 = Y 1*Y 6 := rfl
  have h10 : Y 10 = Y 1*Y 9 := rfl
  have h17 : Y 17 = (Y 9)^2 := rfl
  have h18 : Y 18 = (Y 6)^2 := rfl
  have he : Y 3+Y 4 = m n := sub_add_cancel _ _
  have hb := hq.trans hl
  have hb' := hu.trans hp
  obtain ⟨hpos,hrb,hbq,hqc,_,hc,hg,hrc,hv,hrg,hh,ht,hzg,hz4,hzt,_,_,_,hg2,_,hex,hlog⟩ :=
    cert_moments hn hm (1/3) β le_rfl (by norm_num) hb hb'
  have hf := Fourier.cert_fourier_fixed hn hm
  have hs := square_rows hn hb hb'
  have hw := power_rows hn hm hq hl hu hp
  have hg' := gram_tail hn hm β
  cases hr with
  | neg i => exact neg_nonpos.mpr (hpos i)
  | c => exact sub_nonpos.mpr hc
  | rc => exact sub_nonpos.mpr hrc
  | v => exact sub_nonpos.mpr hv
  | g => exact sub_nonpos.mpr hg
  | rg => exact sub_nonpos.mpr hrg
  | tcap => dsimp only; rw [h0,mul_one]; exact sub_nonpos.mpr ht
  | h => exact sub_nonpos.mpr hh
  | u => dsimp only; rw [h0,mul_one]; exact sub_nonpos.mpr hf.2.1
  | bq => exact sub_nonpos.mpr hbq
  | rb => exact sub_nonpos.mpr hrb
  | zg => exact sub_nonpos.mpr hzg
  | zt => change Y 16 ≤ Y 11/2 at hzt; linarith only [hzt]
  | zcap => exact sub_nonpos.mpr hz4
  | g2 => change Y 17 ≤ Y 9-Y 16 at hg2; linarith only [hg2]
  | c2 =>
    dsimp only; rw [h18]
    have h : 0 ≤ Y 6 := hpos 6
    have h' : Y 6 ≤ 1 := hc
    nlinarith only [mul_le_mul_of_nonneg_left h' h]
  | qcap => change Y 15 ≤ Y 1+Y 5/phiZero at hqc; linarith only [hqc]
  | ut x hx =>
    have h : Y 14 ≤ x-(1+log x)*Y 6 := U_tan hn hx
    dsimp only; rw [h0]; linarith only [h]
  | tt x hx =>
    dsimp only; rw [h0,mul_one]
    exact sub_nonpos.mpr (T_tan hn hm hx)
  | mt x hx =>
    dsimp only; rw [h0,mul_one,he]
    exact sub_nonpos.mpr (m_tan hn hm hx)
  | ct x _ => dsimp only; rw [h0,h18]; nlinarith only [sq_nonneg (x-Y 6)]
  | gt x _ => dsimp only; rw [h0,h17]; nlinarith only [sq_nonneg (x-Y 9)]
  | rt x => dsimp only; rw [h0,h2]; nlinarith only [sq_nonneg (x-Y 1)]
  | variance z hz =>
    dsimp only; rw [h0,mul_one]
    exact CertSupport.variance_row (sharp_variance hn hm).1 hz (sharp_variance hn hm).2
  | expT z hz => exact sub_nonpos.mpr (hex z hz).1
  | tail R t hR ht' => dsimp only; rw [h0,mul_one]; exact hg'.2 R t hR ht'
  | f1 z hz =>
    have h : Y 6 ≤ freq z*Y 5+(2*arctan (z/l)-freq z*z)/π := hf.2.2 z hz
    dsimp only; rw [h0]; linarith only [h]
  | f2 b x hb₀ hx hS =>
    have h : Y 14+b*Y 6 ≤ mult b x*Y 5+(2*(b*arctan x+x/(1+x^2))-mult b x*l*x)/π :=
      hf.1 b hb₀ x hx hS.le
    dsimp only; rw [h0]; linarith only [h]
  | gramD a b => exact (hg'.1 a b).1
  | gramC a b => exact (hg'.1 a b).2
  | sq1 x =>
    have h := (hs x 0 0).1
    simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact sub_nonpos.mpr h
  | sq2 x => dsimp only; rw [mul_comm (Y 16)]; exact sub_nonpos.mpr (hs x 0 0).2.1
  | sq3 x =>
    have h := (hs x 0 0).2.2.1
    unfold Y
    linarith only [h]
  | sq4 a t ha =>
    have h := (hs 0 (-t) 0).2.2.2.1
    have h' := mul_le_mul_of_nonneg_left (three_halves (hpos 6) ha) (sq_nonneg t)
    rw [← show actualY n β 18 = (actualY n β 6)^2 from rfl] at h'
    unfold Y
    rw [show actualY n β 18 / (2*a) = 1 / (2*a) * actualY n β 18 by ring] at h'
    linarith only [h,h']
  | sq5 t y =>
    dsimp only; rw [h0]
    unfold Y
    linarith only [(hs t y 0).2.2.2.2]
  | sq6 a s t =>
    dsimp only; rw [h0]
    unfold Y
    linarith only [(hs s t a).1]
  | logT x hx hx' => exact sub_nonpos.mpr (hlog x hx hx')
  | heatT x hx _ =>
    have h : Y 16 ≤ (1-exp (- -log x)*(1+ -log x))*Y 9+exp (- -log x)*Y 11/2 :=
      heat hn hm (-log x)
    rw [neg_neg,exp_log hx] at h
    linarith only [h]
  | signC s t =>
    dsimp only; rw [h0,h7,h18,h2]
    nlinarith only [sq_nonneg (Y 6-t-s*Y 1)]
  | signG s t =>
    dsimp only; rw [h0,h10,h17,h2]
    nlinarith only [sq_nonneg (Y 9-t-s*Y 1)]
  | plog t z ht' hz => dsimp only; rw [h0,mul_one]; exact hw.1 t z ht' hz
  | p1 t ht' hfi =>
    unfold Y
    linarith only [hw.2 t t ht' ht' hfi hfi]
  | p2 x y hx hy hfi hfi' => exact hw.2 x y hx hy hfi hfi'
  | sharp b hb₀ => exact energyRow_valid hb₀ hn rfl rfl rfl
  | pert b y u a hb₀ hy hy' hu' ha hS =>
    exact perturbRow_valid hb₀ hn hq hl hu hp hy hy' hu' ha hS rfl rfl rfl rfl rfl rfl rfl rfl
  | angular k i j e f s hi hj hi' hj' hS hS' =>
    subst q
    subst p
    have h := R7Shift.cert_shift hn hm hq hl hu hp hp' hi.b hi.b' hi.w hi.l
      (endpoint hi) (endpoint hj) hS hS'
    dsimp only; rw [h0,he]
    unfold R7Shift.lhs R7Shift.tilt at h
    dsimp only [Key.bare] at h
    change (1-max (e:ℝ) (f:ℝ))*1-(k.l:ℝ)*(avg n (fun t => t^2)-(k.b:ℝ)*(avg n id)^2)+
      (k.a:ℝ)*avg n gauss+(k.B:ℝ)*avg n (fun t => t^2*gauss t)-
      (s:ℝ)*(avg n (zeta phiZero β n)+(k.w:ℝ)*avg n (fun t => zeta phiZero β n t*gauss t))-
      max (R7Shift.charge s (N i) (index i.j)) (R7Shift.charge s (N j) (index j.j))*1 ≤ 0
    linarith only [h]

#print axioms valid
end L29Rows
