import Unified.Theory07.GridBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Theory05 at 1f290c377, restricted to the general 224-bit scalar operators
from Series, Bounds, Logarithm and Exponential. -/

noncomputable section
namespace Unified.Theory07.Grid.Series
open Finset
set_option maxHeartbeats 1600000
def coeff (j : ℕ) : ℝ := 1 / (2 * (j : ℝ) + 1)

def horner (D : ℝ → ℝ) (u : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, j => D (u * horner D u n (j+1)) + D (coeff j)

def eps : ℝ := 1 / 2^224

def ratio (m : ℝ) := (m-1)/(m+1)

theorem ratio_bounds {x : ℝ} (h : 1 ≤ x) (h' : x ≤ 2) :
    0 ≤ ratio x ∧ ratio x ≤ 1/3 := by
  have hp : 0 < x+1 := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem exact_sum (w : ℝ) (n j : ℕ) :
    horner id w n j = ∑ i ∈ range n, w^i * coeff (j+i) := by
  induction n generalizing j with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, id_eq, ih, sum_range_succ', mul_sum]
    simp only [pow_zero, one_mul, add_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j+1+i = j+(i+1) by omega, pow_succ]
    ring

theorem series_tail {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    let z := ratio m
    let a := horner id (z^2) 75 0
    0 ≤ Real.log m - 2*z*a ∧ Real.log m - 2*z*a ≤ (1/3:ℝ)^150 := by
  let z := ratio m
  obtain ⟨hz,hz'⟩ := ratio_bounds hm hm'
  have hz1 : z < 1 := by unfold z; linarith
  have back : (1+z)/(1-z) = m := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    have h : z*(m+1) = m-1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have s : (∑ i ∈ range 75, z^(2*i+1)/(2*(i:ℝ)+1)) =
      z * horner id (z^2) 75 0 := by
    rw [exact_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ, pow_mul, zero_add, coeff]
    ring
  have lo := Real.sum_range_le_log_div hz hz1 75
  have hi := Real.log_div_le_sum_range_add hz hz1 75
  rw [back,s] at lo hi
  have hsq : z^2 ≤ 1/9 := by unfold z; nlinarith
  have hp : z^151 ≤ (1/3:ℝ)^151 := pow_le_pow_left₀ hz hz' _
  have ht : z^(2*75+1)/(1-z^2) ≤ (1/3:ℝ)^150/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-z^2)]
    calc
      _ ≤ (1/3:ℝ)^151 := hp
      _ ≤ (1/3:ℝ)^150/2*(8/9) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change 0 ≤ Real.log m - 2*z*horner id (z^2) 75 0 ∧
    Real.log m - 2*z*horner id (z^2) 75 0 ≤ (1/3:ℝ)^150
  constructor <;> linarith only [lo,hi,ht]

theorem tail {m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    let z := ratio m
    let a := horner id (z^2) 75 0
    0 ≤ Real.log m - 2*z*a ∧ Real.log m - 2*z*a ≤ eps := by
  obtain ⟨l,r⟩ := series_tail hm hm'
  exact ⟨l,r.trans (by norm_num [eps])⟩

def series (x : ℝ) (j n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), x^i * j.factorial / (j+i).factorial

theorem series_succ (x : ℝ) (j n : ℕ) :
    series x j (n+1) = 1 + x * series x (j+1) n / ((j:ℝ)+1) := by
  unfold series
  rw [sum_range_succ', pow_zero, one_mul, add_zero,
    div_self (by positivity : (j.factorial:ℝ) ≠ 0), add_comm _ (1:ℝ),
    mul_sum, div_eq_mul_inv (∑ i ∈ range (n+1), _) ((j:ℝ)+1), sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ, show j+(i+1) = j+1+i by omega, Nat.factorial_succ j]
  push_cast
  field_simp

theorem taylor_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    0 ≤ Real.exp x - series x 0 42 ∧ Real.exp x - series x 0 42 ≤ eps := by
  have eq : series x 0 42 = ∑ i ∈ range 43, x^i / i.factorial := by
    simp [series]
  rw [eq]
  refine ⟨sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx _), ?_⟩
  have h := Real.exp_bound' hx (by linarith) (n := 43) (by decide)
  apply (sub_le_iff_le_add').mpr
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (1/4:ℝ)^43 * ((43:ℝ)+1) / ((Nat.factorial 43 : ℝ)*43) := by
      gcongr <;> norm_num
    _ ≤ eps := by norm_num [eps, Nat.factorial]

#print axioms tail
#print axioms taylor_tail
end Unified.Theory07.Grid.Series
end

namespace Unified.Theory07.Grid.Lanes
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def unit : ℕ := 2^224
def rnd (bias a : ℕ) := (a+bias) >>> 224
def ceilQ (a d : ℕ) := (a+(d-1))/d
def odds (hi : Bool) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let k := 2*(74-n)+1
    rnd (if hi then unit-1 else 0) (odds hi z n*z) +
      (if hi then ceilQ unit k else unit/k)
def seriesN (hi : Bool) (z : ℕ) : ℕ → ℕ
  | 0 => unit
  | n+1 =>
    let k := (42-n)*unit
    let p := seriesN hi z n*z
    unit + (if hi then ceilQ p k else p/k)

def Band (l u : ℕ) (x : ℝ) := (l:ℝ) ≤ x*unit ∧ x*unit ≤ (u:ℝ)
theorem pos : (0:ℝ) < unit := by unfold unit; positivity
theorem same : (unit:ℝ) = Fixed.S := by norm_num [unit,Fixed.S]
theorem Band.good {l u x} (h : Band l u x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg l).trans h.1) pos

theorem quot {l u d : ℕ} {x : ℝ} (hd : 0 < d)
    (hl : (l:ℝ) ≤ x*d) (hu : x*d ≤ (u:ℝ)) :
    ((l/d:ℕ):ℝ) ≤ x ∧ x ≤ (ceilQ u d:ℝ) := by
  have hlo : ((l/d:ℕ):ℝ)*d ≤ l := by exact_mod_cast Nat.div_mul_le_self l d
  have hhi : u ≤ ceilQ u d*d := by
    have hm := Nat.mod_lt (u+(d-1)) hd
    have he := Nat.mod_add_div (u+(d-1)) d
    unfold ceilQ
    rw [Nat.mul_comm _ d]
    omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact ⟨le_of_mul_le_mul_right (hlo.trans hl) hd',
    le_of_mul_le_mul_right (hu.trans (by exact_mod_cast hhi)) hd'⟩

theorem product {a b c d : ℕ} {x y : ℝ} (hx : Band a b x) (hy : Band c d y)
    {k : ℕ} (hk : 0 < k) :
    Band (a*c/(k*unit)) (ceilQ (b*d) (k*unit)) (x*y/k) := by
  have h0 : (0:ℕ) < unit := by decide
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have e : x*y/k*unit*((k*unit:ℕ):ℝ) = (x*unit)*(y*unit) := by
    rw [Nat.cast_mul]; field_simp
  apply quot (Nat.mul_pos hk h0)
  · rw [e,Nat.cast_mul]
    exact mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) (mul_nonneg hx.good pos.le)
  · rw [e,Nat.cast_mul]
    exact mul_le_mul hx.2 hy.2 (mul_nonneg hy.good pos.le) (Nat.cast_nonneg _)

theorem mulBand {a b c d : ℕ} {x y : ℝ} (hx : Band a b x) (hy : Band c d y) :
    Band (rnd 0 (a*c)) (rnd (unit-1) (b*d)) (x*y) := by
  simpa only [rnd,Nat.shiftRight_eq_div_pow, Nat.add_zero,one_mul,Nat.cast_one,
    div_one,ceilQ,unit] using product hx hy (by decide : 0 < 1)

theorem addBand {a b c d : ℕ} {x y : ℝ} (hx : Band a b x) (hy : Band c d y) :
    Band (a+c) (b+d) (x+y) := by
  simp only [Band,Nat.cast_add,add_mul]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem reciprocal (k : ℕ) (hk : 0 < k) :
    Band (unit/k) (ceilQ unit k) (1/(k:ℝ)) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have he : 1/(k:ℝ)*unit*k = unit := by field_simp
  exact quot hk he.ge he.le

theorem log_poly {a b x} (hx : Band a b x) (n j : ℕ) (hn : j+n=75) :
    Band (odds false a n) (odds true b n) (Series.horner id x n j) := by
  induction n generalizing j with
  | zero => simp [odds,Series.horner,Band]
  | succ n ih =>
    have ht := mulBand (ih (j+1) (by omega)) hx
    have hc := reciprocal (2*(74-n)+1) (by omega)
    rw [show 74-n=j by omega] at hc
    rw [Series.horner,id_eq,id_eq,mul_comm x]
    simp only [Series.coeff]
    push_cast at hc
    simp only [odds, Bool.false_eq_true,↓reduceIte,show 74-n=j by omega]
    exact addBand ht hc

theorem exp_poly {a b x} (hx : Band a b x) (n j : ℕ) (hn : j+n=42) :
    Band (seriesN false a n) (seriesN true b n) (Series.series x j n) := by
  induction n generalizing j with
  | zero => simp [seriesN,Band,Series.series,Nat.factorial_ne_zero]
  | succ n ih =>
    have ht := product (ih (j+1) (by omega)) hx (show 0 < 42-n by omega)
    rw [show 42-n=j+1 by omega] at ht
    push_cast at ht
    rw [Series.series_succ,mul_comm x]
    simp only [seriesN, Bool.false_eq_true,↓reduceIte,show 42-n=j+1 by omega]
    exact addBand (by simp [Band]) ht

theorem plus_unit {l u x y} (h : Band l u x)
    (hy : 0 ≤ y-x ∧ y-x ≤ Series.eps) : Band l (u+1) y := by
  have e : Series.eps * unit = 1 := by norm_num [Series.eps,unit]
  have ht := mul_le_mul_of_nonneg_right hy.2 pos.le
  have hl := mul_nonneg hy.1 pos.le
  constructor
  · linarith only [hl,h.1]
  · rw [Nat.cast_add,Nat.cast_one]; linarith only [ht,e,h.2]

#print axioms log_poly
#print axioms exp_poly
end Unified.Theory07.Grid.Lanes

namespace Unified.Theory07.Grid.Lanes
open Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem band_nat {a : Interval} {x : ℝ} (ha : inside a x) (hx : 0 ≤ x) :
    Band a.lo.toNat a.hi.toNat x := by
  rw [scaled] at ha
  unfold Band
  rw [same]
  constructor
  · by_cases h : 0 ≤ a.lo
    · rw [← Int.cast_natCast (R := ℝ) a.lo.toNat,Int.toNat_of_nonneg h]; exact ha.1
    · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
      exact mul_nonneg hx scale_pos.le
  · exact ha.2.trans (by exact_mod_cast Int.self_le_toNat a.hi)

theorem band_int {l u x} (h : Band l u x) :
    inside ⟨l,u⟩ x := by
  rw [scaled]
  simp only [Int.cast_natCast,← same]
  exact h

def finishLog (l u : ℕ) :=
  let b := unit-1
  let a := rnd 0 (2*l*odds false (rnd 0 (l*l)) 75)
  let c := rnd b (2*u*odds true (rnd b (u*u)) 75)
  (⟨a,((c+1:ℕ):ℤ)⟩ : Interval)

private theorem finishLog_mem {l u : ℕ} {m : ℝ} (h1 : 1 ≤ m) (h2 : m ≤ 2)
    (h : Band l u (Series.ratio m)) : inside (finishLog l u) (Real.log m) := by
  have hq := mulBand h h
  rw [← sq (Series.ratio m)] at hq
  have ht := log_poly hq 75 0 rfl
  have h2z : Band (2*l) (2*u) (2*Series.ratio m) := by
    simp only [Band,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num),mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩
  have hf := mulBand h2z ht
  have he := Series.tail h1 h2
  have hh := plus_unit hf he
  exact band_int hh

def logUnit (x : Interval) :=
  let z := divide (sub x one) (add x one)
  finishLog z.lo.toNat z.hi.toNat

theorem logUnit_mem {a : Interval} {m : ℝ} (ha : inside a m)
    (hp : 0 ≤ a.lo) (h1 : 1 ≤ m) (h2 : m ≤ 2) : inside (logUnit a) (Real.log m) := by
  let z := divide (sub a one) (add a one)
  have hpos : 0 < (add a one).lo := add_pos_of_nonneg_of_pos hp (by decide : 0 < one.lo)
  have hz : inside z (Series.ratio m) := divide_mem (sub_mem ha one_mem) (add_mem ha one_mem) hpos
  have h := band_nat hz (Series.ratio_bounds h1 h2).1
  exact finishLog_mem h1 h2 h

def shift (n : ℤ) := (n.toNat.log2:ℤ)-224
def mant (n : ℤ) :=
  let k := shift n
  if k < 0 then
    let v := n*2^(-k).toNat
    (⟨v,v⟩ : Interval)
  else divInt ⟨n,n⟩ (2^k.toNat)

def logAt (n : ℤ) := add (logUnit (mant n)) (mul (point (shift n)) (logUnit (point 2)))
def logI (x : Interval) : Interval := ⟨(logAt x.lo).lo,(logAt x.hi).hi⟩

theorem logAt_mem {n : ℤ} (hn : 0 < n) :
    inside (logAt n) (Real.log ((n:ℝ)/S)) := by
  let k := shift n
  let x := (n:ℝ)/S
  let m := x/(2:ℝ)^k
  have hnp : 0 < n.toNat := by omega
  have he : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hi : (2:ℝ)^n.toNat.log2 ≤ n := by
    rw [← he]
    exact_mod_cast Nat.log2_self_le hnp.ne'
  have hu : (n:ℝ) < (2:ℝ)^(n.toNat.log2+1) := by
    rw [← he]
    exact_mod_cast (Nat.lt_log2_self (n := n.toNat))
  have em : m = (n:ℝ)/2^n.toNat.log2 := by
    have hs : (S:ℝ) = 2^224 := by norm_num [S]
    unfold m x k shift
    rw [hs,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,
      show (2:ℝ)^(224:ℤ) = (2:ℝ)^(224:ℕ) by norm_num]
    field_simp
  have h1 : 1 ≤ m := by rw [em,le_div_iff₀ (by positivity),one_mul]; exact hi
  have h2 : m ≤ 2 := by rw [em,div_le_iff₀ (by positivity),mul_comm,← pow_succ]; exact hu.le
  have hm : inside (mant n) m ∧ 0 ≤ (mant n).lo := by
    unfold mant
    dsimp only
    split
    · next hk =>
      have e : ((-k).toNat:ℤ) = -k := Int.toNat_of_nonneg (by unfold k; omega)
      have eq : m = ((n*2^(-k).toNat:ℤ):ℝ)/S := by
        unfold m x
        rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← zpow_natCast (2:ℝ) (-k).toNat,
          e,zpow_neg,div_eq_mul_inv _ ((2:ℝ)^k)]
        ring
      rw [eq]
      exact ⟨atPoint _,mul_nonneg hn.le (by positivity)⟩
    · next hk =>
      have e : (k.toNat:ℤ) = k := Int.toNat_of_nonneg (by unfold k; omega)
      have h := divInt_mem (atPoint n) (show (0:ℤ) < 2^k.toNat by positivity)
      rw [Int.cast_pow,Int.cast_ofNat,← zpow_natCast (2:ℝ) k.toNat,e] at h
      exact ⟨h,Int.ediv_nonneg hn.le (by positivity)⟩
  have ht := logUnit_mem (a := point 2) (m := 2) (by simpa using point_mem 2)
    (by decide) (by norm_num) le_rfl
  have eq : (n:ℝ)/S = m * (2:ℝ)^k := (div_mul_cancel₀ x (by positivity : (2:ℝ)^k ≠ 0)).symm
  rw [eq,Real.log_mul (by linarith) (by positivity), Real.log_zpow]
  exact add_mem (logUnit_mem hm.1 hm.2 h1 h2) (mul_mem (point_mem k) ht)

theorem logI_mem {a : Interval} {x : ℝ} (h : inside a x) (hp : 0 < a.lo) :
    inside (logI a) (Real.log x) := by
  have hl := (ends h).1
  have hu := (ends h).2
  have hz : 0 < (a.lo:ℝ)/S := div_pos (by exact_mod_cast hp) scale_pos
  rw [scaled]
  exact ⟨(scaled.mp (logAt_mem hp)).1.trans (mul_le_mul_of_nonneg_right
    (Real.log_le_log hz hl) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.log_le_log (hz.trans_le hl) hu) scale_pos.le).trans
    (scaled.mp (logAt_mem (hp.trans_le (ordered h)))).2⟩
#print axioms logI_mem
end Unified.Theory07.Grid.Lanes

namespace Unified.Theory07.Grid.Lanes
open Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def squares (bias a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let t := squares bias a n; rnd bias (t*t)

theorem squares_mem {l u x} (h : Band l u (Real.exp x)) (n : ℕ) :
    Band (squares 0 l n) (squares (unit-1) u n) (Real.exp (x*2^n)) := by
  induction n with
  | zero => simpa [squares] using h
  | succ n ih =>
    rw [show x*2^(n+1) = x*2^n+x*2^n by ring,Real.exp_add]
    exact mulBand ih ih

theorem squares_ge {a : ℕ} (h : unit ≤ a) (n : ℕ) : unit ≤ squares 0 a n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [squares,rnd,Nat.shiftRight_eq_div_pow, Nat.add_zero]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2^224)).mpr (Nat.mul_le_mul ih ih)

def halves (n : ℕ) := n.log2-221
def redLo (n : ℕ) := n >>> halves n
def redHi (n : ℕ) := (n + 2^halves n - 1) >>> halves n
def eLo (n : ℕ) := squares 0 (seriesN false (redLo n) 42) (halves n)
def eHi (n : ℕ) := squares (unit-1) (seriesN true (redHi n) 42+1) (halves n)

theorem reduced (n : ℕ) : Band (redLo n) (redHi n) ((n:ℝ)/S/2^(halves n)) := by
  let k := halves n
  have hp : 0 < 2^k := by positivity
  have e : (n:ℝ)/S/2^k*unit*((2^k:ℕ):ℝ) = n := by
    rw [same,Nat.cast_pow,Nat.cast_ofNat]
    have hs := scale_pos
    field_simp
  have ht := quot hp e.ge e.le
  unfold redLo redHi
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.add_sub_assoc (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^halves n)]
  exact ht

theorem exp_pos_band (n : ℕ) :
    Band (eLo n) (eHi n) (Real.exp ((n:ℝ)/S)) := by
  have hs := scale_pos
  have hn : n < 2^(222+halves n) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold halves; omega))
  have hi : (n:ℝ) < 2^(222+halves n) := by exact_mod_cast hn
  rw [pow_add] at hi
  have hu : (n:ℝ)/S/2^halves n ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(halves n)),div_le_iff₀ hs]
    unfold S
    push_cast
    linarith
  have h := plus_unit (exp_poly (reduced n) 42 0 rfl) (Series.taylor_tail (by positivity) hu)
  have ht := squares_mem h (halves n)
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^halves n ≠ 0)] at ht
  exact ht

theorem eLo_pos (n : ℕ) : 0 < eLo n := by
  refine lt_of_lt_of_le (by decide : 0 < unit) (squares_ge ?_ _)
  rw [show (42:ℕ) = 41+1 by rfl,seriesN]
  exact Nat.le_add_right _ _

def expAt (x : ℤ) : Interval :=
  let a : Interval := ⟨eLo x.natAbs,eHi x.natAbs⟩
  if x < 0 then inv a else a

def expI (a : Interval) : Interval := ⟨(expAt a.lo).lo,(expAt a.hi).hi⟩

theorem expAt_mem (n : ℤ) : inside (expAt n) (Real.exp ((n:ℝ)/S)) := by
  have h : inside ⟨eLo n.natAbs,eHi n.natAbs⟩ (Real.exp ((n.natAbs:ℝ)/S)) := by
    rw [scaled]
    simp only [Int.cast_natCast,← same]
    exact exp_pos_band n.natAbs
  unfold expAt
  dsimp only
  split
  · next hn =>
    have he : (n.natAbs:ℝ) = -(n:ℝ) := by rw [← Int.cast_natCast (R := ℝ) n.natAbs,show (n.natAbs:ℤ) = -n by omega,Int.cast_neg]
    rw [he,neg_div,Real.exp_neg] at h
    have hr := inv_mem h (by exact_mod_cast eLo_pos n.natAbs : 0 < (eLo n.natAbs:ℤ))
    rwa [inv_inv] at hr
  · next hn =>
    have he : (n.natAbs:ℝ) = (n:ℝ) := by rw [← Int.cast_natCast (R := ℝ) n.natAbs,show (n.natAbs:ℤ) = n by omega]
    rwa [he] at h

theorem expI_mem {a : Interval} {x : ℝ} (ha : inside a x) :
    inside (expI a) (Real.exp x) := by
  rw [scaled]
  exact ⟨(scaled.mp (expAt_mem a.lo)).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends ha).1) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends ha).2) scale_pos.le).trans (scaled.mp (expAt_mem a.hi)).2⟩
#print axioms expI_mem
end Unified.Theory07.Grid.Lanes
