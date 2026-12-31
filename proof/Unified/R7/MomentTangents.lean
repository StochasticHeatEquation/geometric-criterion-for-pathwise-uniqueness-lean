import Unified.R7.LogLower
import Unified.R7.SharpVariance
import Unified.DotTakeover.Group07.TangentPaper
import Unified.R7.Shift24
import Unified.R7.CertMomentsV2

noncomputable section
namespace L29Moment
open MeasureTheory Real Filter Unified.Theory07 Unified.Theory07.Grid SHEUnified.Group24
set_option maxHeartbeats 2400000
variable {n : ℝ → ℝ} {a h y : ℝ}

def G (n : ℝ → ℝ) := avg n gauss
def T (n : ℝ → ℝ) := avg n (fun t => t^2*gauss t)
def Z (n : ℝ → ℝ) := avg n (fun t => gauss t*(1-gauss t))
def m (n : ℝ → ℝ) := avg n (fun t => t^2)
def C (n : ℝ → ℝ) := interaction (119/100) n n
def lam (h : ℝ) := h^2/(exp h-1-h)
def coef (h : ℝ) := exp (-h)*(lam h-1+h)

theorem affine (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    (a b c d e : ℝ)
    (hp : ∀ t, 0 ≤ a + b*gauss t + c*t^2 + d*(t^2*gauss t) + e*(gauss t*(1-gauss t))) :
    0 ≤ a + b*G n + c*m n + d*T n + e*Z n := by
  obtain ⟨hg,ht⟩ := R7Shift.aux_integrals hn hm
  have hv := zeta_moments phiZero_pos hn (le_refl 0) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [zeta_zero] at hv
  have hz : Integrable (fun x => n x*(gauss x*(1-gauss x))) := by
    refine (hg.sub hv.square).congr ?_
    filter_upwards with x
    change n x*gauss x - n x*gauss x^2 = _
    ring
  let h1 := hn.integrable.const_mul a
  let h2 := hg.const_mul b
  let h3 := hm.const_mul c
  let h4 := ht.const_mul d
  let h5 := hz.const_mul e
  have hh := integral_nonneg_of_ae (μ := volume) (f := fun t =>
    a*n t+b*(n t*gauss t)+c*(n t*t^2)+d*(n t*(t^2*gauss t))+e*(n t*(gauss t*(1-gauss t))))
    (by filter_upwards [hn.nonneg] with t ht'
        simp only [Pi.zero_apply]
        linarith only [mul_nonneg ht' (hp t)])
  erw [integral_add (((h1.add h2).add h3).add h4) h5,integral_add ((h1.add h2).add h3) h4,
    integral_add (h1.add h2) h3,integral_add h1 h2] at hh
  simp only [integral_const_mul,hn.mass,mul_one] at hh
  exact hh

theorem entropy {s : ℝ} (ha : 0 < a) :
    s*exp (-s) ≤ a-(1+log a)*exp (-s) := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (s+log a)) (exp_pos (-s)).le
  rw [← exp_add,show s+log a + -s=log a by ring,exp_log ha] at he
  linarith

theorem two_point (hn : Density n) {f g : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : Integrable (fun t => n t*g t))
    {a b : ℝ} (h : ∀ x, f x ≤ a-b*g x) :
    avg n f ≤ a-b*avg n g := by
  have hh := integral_mono_of_nonneg (f := fun x => n x*f x)
    (by filter_upwards [hn.nonneg] with x hx using mul_nonneg hx (hf x))
    ((hn.integrable.const_mul a).sub (hg.const_mul b)) (by
      filter_upwards [hn.nonneg] with x hx
      change n x*f x ≤ a*n x-b*(n x*g x)
      linarith only [mul_le_mul_of_nonneg_left (h x) hx])
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hn.integrable.const_mul a) (hg.const_mul b),
    integral_const_mul,integral_const_mul,hn.mass,mul_one] at hh
  exact hh

theorem U_tan (hn : Density n) (ha : 0 < a) :
    pairDistance n ≤ a-(1+log a)*C n := by
  let l : ℝ := 119/100
  have hl : 0 < l := by unfold l; norm_num
  refine two_point hn (g := potential l n) (fun x => avg_nonneg hn
    (Eventually.of_forall fun y => mul_nonneg (mul_nonneg hl.le (abs_nonneg _))
      (exp_pos _).le)) (hn.integrable.mul_bdd (potential_meas l hn)
        (Eventually.of_forall (potential_norm hl hn))) ?_
  intro x
  have hi : Integrable (fun y => n y*kernel l x y) := by
    simpa only [mul_comm] using kernel_integrable hl hn x
  have he : potential l n x = avg n (kernel l x) := by
    unfold potential avg
    simp only [mul_comm]
  rw [he]
  refine two_point hn (fun y => mul_nonneg (mul_nonneg hl.le (abs_nonneg _)) (exp_pos _).le) hi ?_
  intro y
  simpa only [kernel,neg_mul] using entropy (s := l*|x-y|) ha

theorem U_log (hn : Density n) : pairDistance n ≤ -C n*log (C n) := by
  have hc : 0 ≤ C n := avg_nonneg hn (Eventually.of_forall fun x =>
    (potential_bounds (by norm_num : (0:ℝ)<119/100) hn x).1)
  rcases hc.eq_or_lt with he|he
  · by_contra! hp
    rw [← he,neg_zero,zero_mul] at hp
    have hh := U_tan hn (half_pos hp)
    rw [← he,mul_zero] at hh
    linarith
  linarith only [U_tan hn he]

theorem T_tan (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (ha : 0 < a) :
    T n ≤ 2*(a-(1+log a)*G n) := by
  have h := affine hn hm a (-(1+log a)) 0 (-1/2) 0 (by
    intro t
    have hh := entropy (s := t^2/2) ha
    unfold gauss
    rw [neg_div]
    linarith only [hh])
  linarith only [h]

theorem m_tan (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (ha : 0 < a) :
    2*(1-log a-G n/a) ≤ m n := by
  have h := affine hn hm (log a-1) (1/a) (1/2) 0 0 (by
    intro t
    have hh := add_one_le_exp (-(t^2)/2-log a)
    rw [Real.exp_sub,exp_log ha] at hh
    unfold gauss
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh])
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem heat (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (h : ℝ) :
    Z n ≤ (1-exp (-h)*(1+h))*G n + exp (-h)*T n/2 := by
  have hh := affine hn hm 0 (1-exp (-h)*(1+h)) 0 (exp (-h)/2) (-1) (by
    intro t
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (h+ -(t^2)/2)) (exp_pos (-h)).le
    rw [← exp_add,show h+ -(t^2)/2 + -h = -(t^2)/2 by ring] at he
    change _ ≤ gauss t at he
    linarith only [mul_le_mul_of_nonneg_right he (gauss_bounds t).1.le])
  linarith only [hh]

theorem lower (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (hy : 0 < y) (hy' : y < 1) :
    (base y+slope y*y)*(1-G n)-slope y*Z n ≤ m n/2 := by
  have hh := affine hn hm (-(base y+slope y*y)) (base y+slope y*y) (1/2) 0 (slope y) (by
    intro t
    have he := log_lower (gauss_bounds t).1 (gauss_bounds t).2 hy hy'
    rw [show log (gauss t) = -(t^2)/2 from Real.log_exp _] at he
    linarith only [he])
  linarith only [hh]

theorem exponential (hn : Density n) (hm : Integrable (fun t => n t*t^2)) (hh : 0 < h) :
    lam h*(1-G n) ≤ (coef h*m n+T n)/2 := by
  have H := affine hn hm (-lam h) (lam h) (coef h/2) (1/2) 0 (by
    intro t
    by_cases ht : t = 0
    · simp [ht,gauss]
    have hs : 0 < t^2/2 := by positivity
    have he : lam h*(1-exp (-(t^2/2)))/(t^2/2) - exp (-(t^2/2)) ≤ coef h :=
      (Unified.Group07.exponential_tangent_paper hh).1.2 ⟨_,hs,rfl⟩
    rw [sub_le_iff_le_add,div_le_iff₀ hs] at he
    unfold gauss
    rw [neg_div]
    linarith only [he])
  linarith only [H]

#print axioms U_log
#print axioms T_tan
#print axioms m_tan
#print axioms lower
#print axioms heat
#print axioms exponential
end L29Moment
