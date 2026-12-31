import Unified.Theory07.Cut
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real Set
noncomputable section
namespace Unified.Theory07

/-- The derivative of the line-to-curve ratio has the sign of
(t-y) times an increasing affine function. This test uses only first derivatives. -/
theorem ratio_max {F d : ℝ → ℝ} {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1)
    (hF : ∀ t ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ F t)
    (hd : Monotone d)
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, ∃ r : ℝ, 0 ≤ r ∧ deriv F t = r * (t-y) * d t)
    (he : F 1 < F y) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : F x ≤ F y := by
  have diff {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
      ∀ t ∈ Icc a b, DifferentiableAt ℝ F t :=
    fun t ht => hF t ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have inc {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b)
      (h : ∀ t ∈ Icc a b, 0 ≤ (t-y)*d t) : F a ≤ F b := by
    have h' := diff ha hb
    have im := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (h' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h' t (interior_subset ht)).differentiableWithinAt) (fun t ht => by
        have ht' : t ∈ Icc a b := interior_subset ht
        obtain ⟨r,hr,heq⟩ := hs t ⟨ha.trans_le ht'.1,ht'.2.trans hb⟩
        rw [heq,mul_assoc]
        exact mul_nonneg hr (h t ht'))
    exact im (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have dy : d y < 0 := by
    by_contra h
    exact he.not_ge (inc hy.1 le_rfl hy.2.le (fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.1) ((le_of_not_gt h).trans (hd ht.1))))
  rcases le_total x y with hxy|hyx
  · exact inc hx.1 hy.2.le hxy fun t ht =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) ((hd ht.2).trans dy.le)
  rcases le_total 0 (d x) with hx'|hx'
  · exact (inc hx.1 le_rfl hx.2 fun t ht =>
      mul_nonneg (sub_nonneg.mpr (hyx.trans ht.1)) (hx'.trans (hd ht.1))).trans he.le
  have h' := diff hy.1 hx.2
  have im := antitoneOn_of_deriv_nonpos (convex_Icc y x)
    (fun t ht => (h' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h' t (interior_subset ht)).differentiableWithinAt) (fun t ht => by
      have ht' : t ∈ Icc y x := interior_subset ht
      obtain ⟨r,hr,heq⟩ := hs t ⟨hy.1.trans_le ht'.1,ht'.2.trans hx.2⟩
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (sub_nonneg.mpr ht'.1))
        ((hd ht'.2).trans hx'))
  exact im (left_mem_Icc.mpr hyx) (right_mem_Icc.mpr hyx) hyx

def baseP (t : ℝ) := t*(2-t)
def height (p y : ℝ) := (baseP y)^p
def linSlope (p y : ℝ) := height p y * (1+2*p*(1-y)/(2-y))
def linOffset (p y u : ℝ) := (linSlope p y - height p y)*u
def ratio (p y t : ℝ) := (linSlope p y*t-linOffset p y y)/(t*(baseP t)^p)
def turning (p y t : ℝ) := (2-y+2*p*(1-y))*t - 2*(1+p)*(1-y)

theorem baseP_pos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < baseP t :=
  mul_pos ht.1 (by linarith [ht.2])

theorem ratio_deriv {p y t : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (ratio p y)
      ((height p y * (2*p) / ((2-y)*t^2*(2-t)*(baseP t)^p)) * (t-y) * turning p y t) t := by
  have ht0 := ht.1
  have h2 : 0 < 2-t := by linarith [ht.2]
  have hy2 : 0 < 2-y := by linarith [hy.2]
  have hp := baseP_pos ht
  have hd : HasDerivAt baseP ((2-t)+t*(-1)) t := by
    convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 2) using 1 <;> try rfl
    ring
  have hn := ((hasDerivAt_id' t).const_mul (linSlope p y)).sub_const (linOffset p y y)
  have hD := (hasDerivAt_id' t).mul (hd.rpow_const (p := p) (Or.inl hp.ne'))
  have hnz : t*(baseP t)^p ≠ 0 := (mul_pos ht0 (rpow_pos_of_pos hp _)).ne'
  convert hn.div hD hnz using 1 <;> try rfl
  simp only [Pi.mul_apply]
  rw [rpow_sub_one hp.ne']
  unfold linOffset linSlope turning baseP
  field_simp
  ring

theorem ratio_support {p y x : ℝ} (hp : 0 < p) (hy : y ∈ Ioo (0:ℝ) 1)
    (hs : linSlope p y ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    linSlope p y*x-linOffset p y y ≤ x*(baseP x)^p := by
  have ht : 0 < height p y := rpow_pos_of_pos (baseP_pos ⟨hy.1,hy.2.le⟩) _
  have h2 : 0 < 2-y := by linarith [hy.2]
  have h1 : 0 < 1-y := sub_pos.mpr hy.2
  have hm : Monotone (turning p y) := by
    intro a b hab
    unfold turning
    exact sub_le_sub (mul_le_mul_of_nonneg_left hab (by positivity)) le_rfl
  have h0 : 0 < linOffset p y y := by
    apply mul_pos _ hy.1
    unfold linSlope
    nlinarith [mul_pos ht (show 0 < 2*p*(1-y)/(2-y) by positivity)]
  have he : ratio p y y = 1 := by
    have hn := mul_pos hy.1 ht
    change (linSlope p y*y-linOffset p y y)/(y*height p y) = 1
    apply (div_eq_iff hn.ne').mpr
    unfold linOffset
    ring
  have he' : ratio p y 1 < ratio p y y := by
    rw [he,ratio]
    have hb : baseP 1 = 1 := by unfold baseP; norm_num
    rw [hb,one_rpow,mul_one,mul_one,div_one]
    linarith
  have h := ratio_max (F := ratio p y) hy (fun t ht' =>
    (ratio_deriv (p := p) hy ht').differentiableAt) hm (fun t ht' => by
      have h2' : 0 < 2-t := by linarith [ht'.2]
      have hbp := baseP_pos ht'
      refine ⟨_,?_,(ratio_deriv (p := p) hy ht').deriv⟩
      positivity) he' hx
  rw [he,ratio,div_le_iff₀ (mul_pos hx.1 (rpow_pos_of_pos (baseP_pos hx) _)),one_mul] at h
  exact h

#print axioms ratio_max
#print axioms baseP_pos
#print axioms ratio_deriv
#print axioms ratio_support
#check ratio_support
end Unified.Theory07
