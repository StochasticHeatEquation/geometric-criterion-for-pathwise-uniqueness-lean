import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group12.Drift

variable {x z w y l m S C : ℝ}

/-- One short lower passage per band. The power 64 leaves a strict
    surplus over the cost exponent 52 at the corner (3/4,12). -/
theorem bands64 {γ : ℝ} {n : ℕ} (hz : 1 ≤ z) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (hn : (64:ℝ) ≤ (n:ℝ)*(1-γ)) :
    (1+z)^64 * (C*(1+z^γ)/(z/(4*((n:ℝ)+1))))^n ≤
      2^64 * (8*((n:ℝ)+1)*C)^n := by
  have pz := zero_lt_one.trans_le hz
  have e : C*(1+z^γ)/(z/(4*((n:ℝ)+1))) ≤ 8*((n:ℝ)+1)*C*z^(γ-1) := by
    rw [Real.rpow_sub_one pz.ne']
    have b : 1+z^γ ≤ 2*z^γ := by linarith [Real.one_le_rpow hz hg]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b hc)
      (by positivity : 0 ≤ z/(4*((n:ℝ)+1)))).trans_eq ?_
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e n)
    (by positivity : 0 ≤ (1+z)^64)).trans
  rw [mul_pow,← Real.rpow_mul_natCast pz.le]
  have tail := Real.rpow_le_rpow_of_exponent_le hz (show (γ-1)*n ≤ -((64:ℕ):ℝ) by
    push_cast
    nlinarith)
  rw [Real.rpow_neg pz.le,Real.rpow_natCast] at tail
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail
    (by positivity : 0 ≤ (8*((n:ℝ)+1)*C)^n)) (by positivity : 0 ≤ (1+z)^64)).trans
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+z) (show 1+z ≤ 2*z by linarith) 64)
    (by positivity : 0 ≤ (8*((n:ℝ)+1)*C)^n * (z^64)⁻¹)).trans
  rw [mul_pow]
  exact le_of_eq (by field_simp)

def weight (l m y z : ℝ) := y ^ l * (1+z)^(-m)

theorem weight_nn (hy : 0 ≤ y) (hz : 0 ≤ z) (l m : ℝ) : 0 ≤ weight l m y z := by
  unfold weight
  positivity

theorem unit_price (hx : 0 ≤ x) (hl : l ∈ Icc (1/8:ℝ) (3/4)) :
    x ^ l ≤ 1 + x := by
  have h := Real.rpow_le_rpow hx (show x ≤ 1+x by linarith) (by linarith [hl.1] : 0 ≤ l)
  apply h.trans
  exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx)
    (show l ≤ 1 by linarith [hl.2])).trans_eq (Real.rpow_one _)

theorem bare (hx : 0 ≤ x) (hw : 0 ≤ w) (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : 0 ≤ m) :
    weight l m x w ≤ 1 + x :=
  (mul_le_of_le_one_right (Real.rpow_nonneg hx _)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hw)
      (neg_nonpos.mpr hm))).trans (unit_price hx hl)

/-- Bound by the maximum exponent if c is above 1, the minimum otherwise. -/
lemma factor_le {u c : ℝ} (hu : 0 < u) (hu' : u ≤ c) (hm : m ∈ Icc (6:ℝ) 12) :
    u ^ m ≤ if c ≤ 1 then c^6 else c^12 := by
  have cp := hu.trans_le hu'
  apply (Real.rpow_le_rpow hu.le hu' (by linarith [hm.1] : 0 ≤ m)).trans
  split
  next h =>
    simpa using Real.rpow_le_rpow_of_exponent_ge cp h hm.1
  next h =>
    simpa using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hm.2

/-- Deterministic compensation for a large downward deviation. -/
lemma rare (hx : 0 ≤ x) (hz : 1 ≤ z) (hl : l ∈ Icc (1/8:ℝ) (3/4)) :
    x^l * z^12 ≤ (1+x+z^52) / z := by
  have zp := zero_lt_one.trans_le hz
  rw [le_div_iff₀ zp,mul_assoc,← pow_succ]
  by_cases h : x ≤ z^52
  · have h₁ := Real.rpow_le_rpow hx h (by linarith [hl.1] : 0 ≤ l)
    rw [← Real.rpow_natCast_mul zp.le] at h₁
    have h₂ := h₁.trans (Real.rpow_le_rpow_of_exponent_le hz
      (show (↑(52:ℕ):ℝ)*l ≤ (↑(39:ℕ):ℝ) by push_cast; linarith [hl.2]))
    rw [Real.rpow_natCast] at h₂
    apply (mul_le_mul_of_nonneg_right h₂ (pow_nonneg zp.le 13)).trans
    rw [← pow_add]
    exact le_add_of_nonneg_left (by positivity)
  · have h₁ : 1 ≤ x := (one_le_pow₀ hz (n:=52)).trans (le_of_not_ge h)
    have h₂ := Real.rpow_le_rpow (pow_nonneg zp.le _) (le_of_not_ge h)
      (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul zp.le,show (↑(52:ℕ):ℝ)*(1/4) = (↑(13:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at h₂
    apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h₁ hl.2) h₂
      (pow_nonneg zp.le _) (by positivity)).trans
    rw [← Real.rpow_add (zero_lt_one.trans_le h₁),show (3/4:ℝ)+1/4=1 by norm_num,
      Real.rpow_one]
    linarith [pow_nonneg zp.le 52]

def coeff (S : ℝ) : ℝ := if 4/S ≤ 1 then (4/S)^6 else (4/S)^12

lemma coeff_pos (hs : 0 < S) : 0 ≤ coeff S := by
  unfold coeff
  split <;> positivity

lemma ratio_bound (hs : 0 < S) (hx : 0 ≤ x) (hz : 1 ≤ z) (hw : 0 ≤ w)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12) (i : ℝ)
    (drop : (w ≤ S*z/2 ∧ i=1) ∨ (S*z/2 < w ∧ i=0)) :
    x^l * ((1+z)/(1+w))^m ≤
      coeff S * (1+x) + (1+x+(1+z)^52*i)/(1+z) := by
  have zp := zero_lt_one.trans_le hz
  have hp : 0 < (1+z)/(1+w) := by positivity
  rcases drop with ⟨_,rfl⟩|⟨hi,rfl⟩
  · have lo : 1 < 1 + z := by linarith
    have f := factor_le hp (div_le_self (by positivity) (le_add_of_nonneg_right hw)) hm
    rw [ite_eq_right (not_le.mpr lo)] at f
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ x^l)).trans
      ((rare hx lo.le hl).trans (le_add_of_nonneg_left
        (mul_nonneg (coeff_pos hs) (by positivity))))
  · have r : (1+z)/(1+w) ≤ 4/S := by
      rw [div_le_div_iff₀ (by positivity) hs]
      nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
    exact (mul_le_mul (unit_price hx hl) (factor_le hp r hm) (by positivity)
      (by positivity)).trans ((mul_comm _ (coeff S)).le.trans
        (le_add_of_nonneg_right (by positivity)))

lemma factor_id (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    weight l m x w = weight l m y z * ((x/y)^l * ((1+z)/(1+w))^m) := by
  have p := Real.rpow_pos_of_pos hy l
  have q := Real.rpow_pos_of_pos (show 0 < 1+z by positivity) m
  rw [weight,weight,Real.div_rpow hx hy.le,Real.div_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)]
  field_simp

lemma speed {d k D : ℝ} (hd : 0 < d) (ud : d ≤ 1/1024)
    (hk : 1/2 ≤ k) (hD : 1 ≤ D) (tiny : 8192 * Real.sqrt D * d < 1) :
    coeff (d^(-k)) * (1 + d^(-k) * Real.sqrt D) < d^(3/2:ℝ) := by
  let A := d^(-k)
  have ap : 0 < A := Real.rpow_pos_of_pos hd _
  have sp := Real.sqrt_pos.mpr hd
  have e : (Real.sqrt d)⁻¹ ≤ A := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (neg_le_neg hk)
  have sq := Real.sq_sqrt hd.le
  have h : 4 ≤ A := by
    apply le_trans _ e
    rw [← one_div,le_div_iff₀ sp]
    nlinarith
  have y : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hD
  have c : coeff A = (4/A)^6 := ite_eq_left ((div_le_one ap).mpr h)
  have r : d^(3/2:ℝ) = d * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hd,Real.rpow_one]
  change coeff A * (1 + A * Real.sqrt D) < _
  rw [c,r]
  calc
    _ ≤ (4/A)^6 * (2 * Real.sqrt D * A) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left y ap.le]) (by positivity)
    _ = 8192 * Real.sqrt D * (A⁻¹)^5 := by field_simp; ring
    _ ≤ 8192 * Real.sqrt D * (Real.sqrt d)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by have z := inv_anti₀ (inv_pos.mpr sp) e; rwa [inv_inv] at z) _) (by positivity)
    _ = (8192 * Real.sqrt D * d) * (d * Real.sqrt d) := by
      rw [show Real.sqrt d ^ 5 = (Real.sqrt d ^ 2)^2 * Real.sqrt d by ring,sq]
      ring
    _ < d * Real.sqrt d := mul_lt_of_lt_one_left (by positivity) tiny

/-- Two bounds for fractional powers with a free parameter a.
    Here l varies over the full closed real interval. -/
lemma two_slopes {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hl : l ∈ Icc (1/8:ℝ) (3/4)) :
    x^l ≤ a + x/a^8 ∧ x^l ≤ a*x + (a⁻¹)^3 := by
  have p : 0 ≤ l := by linarith [hl.1]
  constructor
  · rcases le_total x (a^8) with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply (Real.rpow_le_rpow hx h p).trans
      rw [← Real.rpow_natCast_mul ha.le]
      exact (Real.rpow_le_rpow_of_exponent_ge ha ha'
        (show (1:ℝ) ≤ ↑(8:ℕ)*l by push_cast; linarith [hl.1])).trans_eq (Real.rpow_one a)
    · have h₁ : 1 ≤ x/a^8 := (one_le_div (by positivity)).mpr h
      have e : x ≤ x/a^8 := le_div_self hx (by positivity) (pow_le_one₀ ha.le ha')
      apply le_add_of_nonneg_of_le ha.le
      exact (Real.rpow_le_rpow hx e p).trans ((Real.rpow_le_rpow_of_exponent_le h₁
        (show l ≤ 1 by linarith [hl.2])).trans_eq (Real.rpow_one _))
  · have inv := (one_le_inv₀ ha).mpr ha'
    rcases le_total x ((a⁻¹)^4) with h|h
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (Real.rpow_le_rpow hx h p).trans
      rw [← Real.rpow_natCast_mul (inv_nonneg.mpr ha.le)]
      simpa using Real.rpow_le_rpow_of_exponent_le inv
        (show (↑(4:ℕ):ℝ)*l ≤ 3 by push_cast; linarith [hl.2])
    · have h₁ : 1 ≤ x := (one_le_pow₀ inv).trans h
      have h₂ := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/4)
      rw [← Real.rpow_natCast_mul (inv_nonneg.mpr ha.le),
        show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one] at h₂
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [← div_le_iff₀' ha,div_eq_mul_inv]
      apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h₁ hl.2) h₂
        (by positivity) (by positivity)).trans
      rw [← Real.rpow_add (zero_lt_one.trans_le h₁),show (3/4:ℝ)+1/4=1 by norm_num,
        Real.rpow_one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z U : Ω → ℝ} {B a : ℝ}

theorem mean_large (iy : Integrable Y P) (ny : ∀ w, 0 ≤ Y w) (nz : ∀ w, 0 ≤ Z w)
    (hy : 0 < y) (hz : 1 ≤ z) (hs : 0 < S)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12)
    (iw : Integrable (fun w => weight l m (Y w) (Z w)) P)
    (mean : (∫ w, Y w ∂P) ≤ B * y)
    (me : MeasurableSet {w | Z w ≤ S*z/2})
    (tail : (1+z)^64 * P.real {w | Z w ≤ S*z/2} ≤ C) :
    (∫ w, weight l m (Y w) (Z w) ∂P) ≤
      (coeff S * (1+B) + ((1+B)+C)/(1+z)) * weight l m y z := by
  let A := {w | Z w ≤ S*z/2}
  let F w := 1 + Y w / y
  let T w := (1+z)^52 * A.indicator (fun _ => (1:ℝ)) w
  have i : Integrable F P := (integrable_const (1:ℝ)).add (iy.div_const _)
  have j : Integrable T P := ((integrable_const (1:ℝ)).indicator me).const_mul _
  have mi : (∫ w, F w ∂P) ≤ 1+B := by
    unfold F
    rw [integral_add (integrable_const _) (iy.div_const _), integral_const, probReal_univ,
      one_smul,integral_div]
    exact add_le_add le_rfl ((div_le_iff₀ hy).mpr mean)
  have mj : (∫ w, T w ∂P) ≤ C := by
    unfold T
    rw [integral_const_mul,integral_indicator_const _ me,smul_eq_mul,mul_one]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ 1+z by linarith) (by norm_num : 52 ≤ 64))
      measureReal_nonneg).trans tail
  have nw := weight_nn hy.le (zero_le_one.trans hz) l m
  have ij : Integrable (fun w => F w + T w) P := i.add j
  have h : (∫ w, weight l m (Y w) (Z w) ∂P) ≤
      ∫ w, weight l m y z * (coeff S * F w + (F w + T w)/(1+z)) ∂P := by
    apply integral_mono iw (((i.const_mul _).add (ij.div_const _)).const_mul _)
    intro w
    change weight l m (Y w) (Z w) ≤ weight l m y z * (coeff S * F w + (F w + T w)/(1+z))
    rw [factor_id (ny w) hy (zero_le_one.trans hz) (nz w)]
    apply mul_le_mul_of_nonneg_left _ nw
    apply ratio_bound hs (div_nonneg (ny w) hy.le) hz (nz w) hl hm (A.indicator (fun _ => (1:ℝ)) w)
    by_cases a : w ∈ A
    · exact .inl ⟨a,indicator_of_mem a _⟩
    exact .inr ⟨lt_of_not_ge a,indicator_of_notMem a _⟩
  rw [integral_const_mul,integral_add (i.const_mul _) (ij.div_const _),integral_const_mul,
    integral_div,integral_add i j] at h
  rw [mul_comm _ (weight l m y z)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left mi (coeff_pos hs))
      (div_le_div_of_nonneg_right (add_le_add mi mj) (by linarith))) nw)

theorem mean_base (iy : Integrable Y P) (ny : ∀ w, 0 ≤ Y w) (nz : ∀ w, 0 ≤ Z w)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : 0 ≤ m)
    (iw : Integrable (fun w => weight l m (Y w) (Z w)) P)
    (mean : (∫ w, Y w ∂P) ≤ B) :
    (∫ w, weight l m (Y w) (Z w) ∂P) ≤ 1+B := by
  have h : (∫ w, weight l m (Y w) (Z w) ∂P) ≤ ∫ w, (1+Y w) ∂P :=
    integral_mono iw ((integrable_const _).add iy) (fun w => bare (ny w) (nz w) hl hm)
  rw [integral_add (integrable_const _) iy,integral_const,probReal_univ,one_smul] at h
  exact h.trans (add_le_add le_rfl mean)

/-- The exceptional event is occupation of a fixed compact output window.
    On the complement a twice wider heat probe pays for the entire tail. -/
theorem mean_low {A : Set Ω} {R : ℝ} (iy : Integrable Y P) (iu : Integrable U P)
    (ny : ∀ w, 0 ≤ Y w) (nu : ∀ w, 0 ≤ U w) (nz : ∀ w, 0 ≤ Z w)
    (hy : 0 < y) (hz : 0 ≤ z) (zr : z ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12)
    (iw : Integrable (fun w => weight l m (Y w) (Z w)) P)
    (hb : 0 ≤ B) (eY : (∫ w, Y w ∂P) ≤ B*y) (eU : (∫ w, U w ∂P) ≤ B*y)
    (ma : MeasurableSet A)
    (small : (∫ w, Y w ∂P) ≤ a^9 * y ∨
      (P.real A ≤ a^4 ∧ ∀ w ∉ A, Y w ≤ a^9 * U w)) :
    (∫ w, weight l m (Y w) (Z w) ∂P) ≤
      (a * (2+2*B) * (1+R)^12) * weight l m y z := by
  let F w := Y w / y
  let G w := U w / y
  let I w := A.indicator (fun _ => (1:ℝ)) w
  have fi : Integrable F P := iy.div_const y
  have gi : Integrable G P := iu.div_const y
  have ii : Integrable I P := (integrable_const _).indicator ma
  have jf : (∫ w, F w ∂P) ≤ B := by
    unfold F
    rw [integral_div]
    exact (div_le_iff₀ hy).mpr eY
  have jg : (∫ w, G w ∂P) ≤ B := by
    unfold G
    rw [integral_div]
    exact (div_le_iff₀ hy).mpr eU
  have jr : 1 ≤ 1+R := le_add_of_nonneg_right (hz.trans zr)
  have np := weight_nn hy.le hz l m
  have prod : 0 ≤ weight l m y z * (1+R)^12 :=
    mul_nonneg np (pow_nonneg (zero_le_one.trans jr) _)
  have point (w) : weight l m (Y w) (Z w) ≤
      (weight l m y z * (1+R)^12) * F w ^ l := by
    rw [factor_id (ny w) hy hz (nz w),mul_assoc,mul_comm ((1+R)^12)]
    apply mul_le_mul_of_nonneg_left _ np
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg (ny w) hy.le) _)
    exact (Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith [nz w]))
      ((div_le_self (by linarith) (le_add_of_nonneg_right (nz w))).trans (add_le_add le_rfl zr))
      (by linarith [hm.1] : 0 ≤ m)).trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le jr hm.2)
  have lift (H : Ω → ℝ) (ih : Integrable H P) (bound : ∀ w, F w ^ l ≤ H w)
      (cost : (∫ w, H w ∂P) ≤ a*(2+2*B)) :
      (∫ w, weight l m (Y w) (Z w) ∂P) ≤
        (a * (2+2*B) * (1+R)^12) * weight l m y z := by
    have q : (∫ w, weight l m (Y w) (Z w) ∂P) ≤
        ∫ w, (weight l m y z * (1+R)^12)*H w ∂P :=
      integral_mono iw (ih.const_mul _)
        (fun w => (point w).trans (mul_le_mul_of_nonneg_left (bound w) prod))
    rw [integral_const_mul] at q
    exact q.trans ((mul_le_mul_of_nonneg_left cost prod).trans_eq (by ring))
  rcases small with q|⟨p,tail⟩
  · apply lift (fun w => a + F w/a^8) ((integrable_const _).add (fi.div_const _))
      (fun w => (two_slopes ha ha' (div_nonneg (ny w) hy.le) hl).1)
    rw [integral_add (integrable_const _) (fi.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have low : (∫ w, F w ∂P) ≤ a^9 := by
      unfold F
      rw [integral_div]
      exact (div_le_iff₀ hy).mpr q
    have h : (∫ w, F w ∂P) / a^8 ≤ a := (div_le_iff₀ (by positivity)).mpr (by
      rw [← pow_succ']; exact low)
    nlinarith
  let H w := a + a*F w + a*G w + (a⁻¹)^3 * I w
  have i₁ : Integrable (fun w => a + a * F w) P := (integrable_const _).add (fi.const_mul _)
  have i₂ : Integrable (fun w => a + a * F w + a*G w) P := i₁.add (gi.const_mul _)
  apply lift H (i₂.add (ii.const_mul _))
  · intro w
    have pf : 0 ≤ F w := div_nonneg (ny w) hy.le
    have pg : 0 ≤ G w := div_nonneg (nu w) hy.le
    obtain ⟨low,hi⟩ := two_slopes ha ha' pf hl
    unfold H I
    by_cases mem : w ∈ A
    · rw [indicator_of_mem mem,mul_one]
      linarith [mul_nonneg ha.le pg]
    rw [indicator_of_notMem mem,mul_zero]
    have le : F w / a^8 ≤ a * G w := by
      rw [div_le_iff₀ (by positivity)]
      apply (div_le_div_of_nonneg_right (tail w mem) hy.le).trans
      unfold G
      exact le_of_eq (by ring)
    linarith [mul_nonneg ha.le pf]
  · have ie : (∫ w, I w ∂P) = P.real A := by
      unfold I
      rw [integral_indicator_const _ ma,smul_eq_mul,mul_one]
    unfold H
    rw [integral_add i₂ (ii.const_mul _), integral_add i₁ (gi.const_mul _),
      integral_add (integrable_const _) (fi.const_mul _), integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_const_mul,integral_const_mul,ie]
    have err := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (a⁻¹)^3)
    rw [show (a⁻¹)^3*a^4 = a by field_simp] at err
    linarith [mul_le_mul_of_nonneg_left jf ha.le,mul_le_mul_of_nonneg_left jg ha.le]

end SHEUnified.Group12.Drift
end

#check SHEUnified.Group12.Drift.bands64
#print axioms SHEUnified.Group12.Drift.bands64
#check SHEUnified.Group12.Drift.ratio_bound
#print axioms SHEUnified.Group12.Drift.ratio_bound
#check SHEUnified.Group12.Drift.speed
#print axioms SHEUnified.Group12.Drift.speed
#check SHEUnified.Group12.Drift.two_slopes
#print axioms SHEUnified.Group12.Drift.two_slopes
#check SHEUnified.Group12.Drift.mean_large
#print axioms SHEUnified.Group12.Drift.mean_large
#check SHEUnified.Group12.Drift.mean_base
#print axioms SHEUnified.Group12.Drift.mean_base
#check SHEUnified.Group12.Drift.mean_low
#print axioms SHEUnified.Group12.Drift.mean_low
