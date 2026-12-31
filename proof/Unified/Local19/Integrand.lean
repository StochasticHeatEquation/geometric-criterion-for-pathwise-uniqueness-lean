import Unified.Local19.ComplexKernel

/-! Input discs for the two applications of gauss-hermite-remainder
in cert-quadrature-proof (25b7dffd). -/

noncomputable section
open Metric

namespace Unified.Local19

theorem DiscBound.product {s : Set ℝ} {f g : ℝ → ℝ} {b A B : ℝ}
    (hf : DiscBound s f b A) (hg : DiscBound s g b B) :
    DiscBound s (fun x => f x * g x) b (A * B) := by
  intro x hx
  obtain ⟨F,hF,hA,he⟩ := hf x hx
  obtain ⟨G,hG,hB,he'⟩ := hg x hx
  refine ⟨F * G, fun z hz => (hF z hz).mul (hG z hz), ?_, ?_⟩
  · intro z hz
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))
  · intro y hy hy'
    rw [Pi.mul_apply, he y hy hy', he' y hy hy', Complex.ofReal_mul]

variable {x β a v M l : ℝ}

theorem kernel_disc (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) {s : Set ℝ} {b c A : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hl : ∀ y ∈ s, c ≤ y - b)
    (hA : ∀ z : ℂ, c ≤ z.re → ‖kernelC ((2-β)*x) ((2-β)*x+β-1) z‖ ≤ A) :
    DiscBound s (kernel0 x β) b A := by
  intro y hy
  have hd := (rectangle_bounds hx hβ).1
  have hr (z : ℂ) (hz : z ∈ ball (y : ℂ) b) : c ≤ z.re := by
    have h : |z.re - y| < b := by
      simpa using (Complex.abs_re_le_norm (z - y)).trans_lt (mem_ball_iff_norm.mp hz)
    linarith [(abs_lt.mp h).1, hl y hy]
  exact ⟨kernelC ((2-β)*x) ((2-β)*x+β-1), fun z hz => kernelC_analytic hd
    (hc.trans_le (hr z hz)) _, fun z hz => hA z (hr z hz),
    fun u hu _ => kernelC_real hd (by linarith [hl u hu])⟩

def integrand (x β v : ℝ) (i : Fin 20) (s : ℝ) := kernel0 x β s * shifted v i s

theorem integrand_dyadic (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
    (ha : 0 < a) (ha1 : a ≤ 1) (hm : 1 ≤ M) (hma : 1 ≤ M ^ 3 * a) :
    DiscBound (Set.Icc a (2*a)) (integrand x β v i) (7*a/8) (64*M) := by
  rw [show 64*M = 4*M*16 by ring]
  obtain ⟨hd, hd1, ht⟩ := rectangle_bounds hx hβ
  refine DiscBound.product (f := kernel0 x β) ?_ (shift_dyadic_disc hv i ha ha1)
  exact kernel_disc hx hβ (c := a/8) (by positivity) (by positivity)
    (fun y hy => by linarith [hy.1]) (fun z hz =>
      kernelC_near hd (by linarith) ht ha ha1 hz hm hma)

theorem integrand_large (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) (hl : 2 ≤ l) :
    DiscBound (Set.Icc l (l+3/2)) (integrand x β v i) (7/5) 2000 := by
  rw [show (2000 : ℝ) = 2*1000 by norm_num]
  obtain ⟨hd, hd1, ht⟩ := rectangle_bounds hx hβ
  refine DiscBound.product (f := kernel0 x β) ?_ (shift_large_disc hv i hl)
  refine kernel_disc hx hβ (c := 3/5) (by norm_num) (by norm_num)
    (fun y hy => by linarith [hy.1]) ?_
  intro z hz
  have h := decay_half hd hd1 hz
  exact (kernelC_far ht h).trans (h.trans (by norm_num))

theorem dyadic_majorant (j : ℕ) :
    1 ≤ (4/3 : ℝ) ^ j ∧ 1 ≤ ((4/3 : ℝ) ^ j) ^ 3 * (1/2) ^ j ∧
      (4/3 : ℝ) ^ j * (1/2) ^ j = (2/3 : ℝ) ^ j := by
  rw [pow_right_comm, ← mul_pow, ← mul_pow]
  exact ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num), by norm_num⟩

theorem integrand_power (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20) (j : ℕ) :
    DiscBound (Set.Icc ((1/2)^j) (2*(1/2)^j)) (integrand x β v i) (7*(1/2)^j/8)
      (64*(4/3)^j) :=
  integrand_dyadic hx hβ hv i (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (dyadic_majorant j).1 (dyadic_majorant j).2.1

end Unified.Local19
