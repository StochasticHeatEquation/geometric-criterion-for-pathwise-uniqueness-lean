import Unified.Theory09.Cutoff

open Real MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory09

/-- A second derivative in the active physical coordinate. The orientation
is +1 for the first coordinate and -1 after swapping the variables. -/
def d2 (w χ p : ℝ → ℝ) (s b x y : ℝ) :=
  deriv (deriv (fun t => w t * w y * (χ t * χ y * p (s*(t-y)) / b))) x

private theorem product2 {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (b x : ℝ) :
    deriv (deriv (fun t => f t * g t * b)) x =
      (f'' x * g x + 2*f' x*g' x + f x*g'' x)*b := by
  have e : deriv (fun t => f t * g t * b) = fun t => (f' t*g t+f t*g' t)*b := by
    funext t
    exact (((hf t).mul (hg t)).mul_const b).deriv
  rw [e]
  have h := ((((hf' x).mul (hg x)).add ((hf x).mul (hg' x))).mul_const b).deriv
  simp only [Pi.add_apply, Pi.mul_apply] at h
  exact h.trans (by ring)

theorem d2_eq {w u v χ α β p q r : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (u x) x) (hu : ∀ x, HasDerivAt u (v x) x)
    (hc : ∀ x, HasDerivAt χ (α x) x) (ha : ∀ x, HasDerivAt α (β x) x)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, HasDerivAt q (r x) x)
    (s b x y : ℝ) :
    d2 w χ p s b x y =
      ((v x*χ x + 2*u x*α x + w x*β x)*p (s*(x-y)) +
        2*(u x*χ x + w x*α x)*(q (s*(x-y))*s) +
        w x*χ x*(r (s*(x-y))*s*s))*(w y*χ y/b) := by
  let F := fun t => w t*χ t
  let G := fun t => p (s*(t-y))
  have hf (t : ℝ) : HasDerivAt F (u t*χ t + w t*α t) t := (hw t).mul (hc t)
  have hf' (t : ℝ) : HasDerivAt (fun z => u z*χ z + w z*α z)
      (v t*χ t+2*u t*α t+w t*β t) t := by
    rw [show v t*χ t+2*u t*α t+w t*β t =
      v t*χ t+u t*α t+(u t*α t+w t*β t) by ring]
    exact ((hu t).mul (hc t)).add ((hw t).mul (ha t))
  have he (t : ℝ) : HasDerivAt (fun z => s*(z-y)) s t := by
    simpa using (((hasDerivAt_id' t).sub_const y).const_mul s)
  have hg (t : ℝ) : HasDerivAt G (q (s*(t-y))*s) t := (hp _).comp t (he t)
  have hg' (t : ℝ) : HasDerivAt (fun z => q (s*(z-y))*s) (r (s*(t-y))*s*s) t :=
    ((hq _).comp t (he t)).mul_const s
  unfold d2
  rw [show (fun t => w t * w y * (χ t * χ y * p (s*(t-y)) / b)) =
    (fun t => F t * G t * (w y*χ y/b)) by funext t; unfold F G; ring]
  exact product2 hf hf' hg hg' _ _

/-- Six product-rule terms contribute with multiplicities 1,2,1,2,2,1.
The approximant need not be symmetric. -/
theorem d2_bound {w u v χ α β p q r f g h : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (u x) x) (hu : ∀ x, HasDerivAt u (v x) x)
    (hc : ∀ x, HasDerivAt χ (α x) x) (ha : ∀ x, HasDerivAt α (β x) x)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, HasDerivAt q (r x) x)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    {s b x y E : ℝ} (hs : s = 1 ∨ s = -1)
    (h₁ : |v x*w y*(χ x*χ y*p (s*(x-y))/b - f (s*(x-y)))| ≤ E)
    (h₂ : |u x*w y*(α x*χ y*p (s*(x-y))/b)| ≤ E)
    (h₃ : |w x*w y*(β x*χ y*p (s*(x-y))/b)| ≤ E)
    (h₄ : |u x*w y*(χ x*χ y*q (s*(x-y))/b - g (s*(x-y)))| ≤ E)
    (h₅ : |w x*w y*(α x*χ y*q (s*(x-y))/b)| ≤ E)
    (h₆ : |w x*w y*(χ x*χ y*r (s*(x-y))/b - h (s*(x-y)))| ≤ E) :
    |d2 w χ p s b x y - d2 w (fun _ => 1) f s 1 x y| ≤ 9*E := by
  rw [d2_eq hw hu hc ha hp hq, d2_eq hw hu
    (fun t => hasDerivAt_const t (1:ℝ)) (fun t => hasDerivAt_const t (0:ℝ)) hf hg]
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  have h₃' := abs_le.mp h₃
  have h₄' := abs_le.mp h₄
  have h₅' := abs_le.mp h₅
  have h₆' := abs_le.mp h₆
  simp only [div_eq_mul_inv] at *
  rcases hs with rfl|rfl <;> apply abs_le.mpr <;> constructor <;>
    linarith only [h₁'.1,h₁'.2,h₂'.1,h₂'.2,h₃'.1,h₃'.2,h₄'.1,h₄'.2,h₅'.1,h₅'.2,h₆'.1,h₆'.2]

#print axioms d2_eq
#print axioms d2_bound
end Unified.Theory09

namespace Unified.Theory09

structure WeightControl (u : ℝ → ℝ) (K R δ : ℝ) : Prop where
  bound : ∀ x, |u x| ≤ K
  tail : ∀ x, R ≤ |x| → |u x| ≤ δ

open Polynomial in
/-- One and the same smooth tensor sum works for both pure second
derivatives of the heat-weighted kernel, with an explicit global error. -/
theorem heat_window {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (hb : ∀ x, |f x| ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ K ≥ L, ∀ R ≥ (1:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1,
    ∃ p : ℝ[X], SmoothSum (cutKernel (cut R) p ε) ∧
      (∀ x y, |cutKernel (cut R) p ε x y| ≤ 1) ∧
      (∀ t ∈ Icc (-(4*R)) (4*R), |p.eval t - f t| ≤ ε ∧
       |p.derivative.eval t - g t| ≤ ε ∧ |p.derivative.derivative.eval t - h t| ≤ ε) ∧
      ∀ (w u v : ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ x, HasDerivAt w (u x) x) → (∀ x, HasDerivAt u (v x) x) →
      WeightControl w K R δ → WeightControl u K R δ → WeightControl v K R δ →
      (∀ t, |g t| ≤ K) → (∀ t, |h t| ≤ K) →
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x y,
      |d2 w (cut R) (fun t => p.eval t) s (1+ε) x y - d2 w (fun _ => 1) f s 1 x y| ≤
        9*(K^2 * (K^2 * (ε * (1+K))) + δ*K * (K^2*(K+1) + K^2*K)) := by
  obtain ⟨L,hl,hT⟩ := weighted_tensor hf hg hh hb
  refine ⟨L,hl,fun K hk R hr ε he => ?_⟩
  obtain ⟨p,hs,hm,hjet,h₀,h₁,h₂,ht⟩ := hT K hk R hr ε he
  refine ⟨p,hs,hm,hjet,?_⟩
  intro w u v δ hδ hw hu hw' hu' hv' hG hH s hor x y
  have hF (t : ℝ) := (hb t).trans (hl.trans hk)
  have hd := contDiff_infty_iff_deriv.mp (cut_data hr).1
  have hd' := contDiff_infty_iff_deriv.mp hd.2
  let E := K^2 * (K^2 * (ε * (1+K))) + δ*K * (K^2*(K+1) + K^2*K)
  have H (P F U α : ℝ → ℝ) (c : ℝ)
      (hj : P = (fun t => p.eval t) ∧ F = f ∨
       P = (fun t => p.derivative.eval t) ∧ F = g ∨
       P = (fun t => p.derivative.derivative.eval t) ∧ F = h)
      (hU : WeightControl U K R δ) (hα : Window α c R K) (hB : ∀ r, |F r| ≤ K) :
      |U x*w y*(α x*cut R y*P (s*(x-y))/(1+ε) - c*F (s*(x-y)))| ≤ E := by
    rcases hor with rfl|rfl
    · simpa only [one_mul,mul_one] using
        ht P F U w α (cut R) c 1 δ hδ hj hα h₀ hU.bound hw'.bound hU.tail hw'.tail hB x y
    · rw [show (-1:ℝ)*(x-y) = y-x by ring,mul_comm (U x),mul_comm (α x)]
      simpa only [one_mul] using
        ht P F w U (cut R) α 1 c δ hδ hj h₀ hα hw'.bound hU.bound hw'.tail hU.tail hB y x
  refine d2_bound hw hu (fun t => (hd.1 t).hasDerivAt) (fun t => (hd'.1 t).hasDerivAt)
    p.hasDerivAt p.derivative.hasDerivAt hf hg hor ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [one_mul] using H _ f v _ _ (.inl ⟨rfl,rfl⟩) hv' h₀ hF
  · simpa only [zero_mul,sub_zero] using H _ f u _ _ (.inl ⟨rfl,rfl⟩) hu' h₁ hF
  · simpa only [zero_mul,sub_zero] using H _ f w _ _ (.inl ⟨rfl,rfl⟩) hw' h₂ hF
  · simpa only [one_mul] using H _ g u _ _ (.inr (.inl ⟨rfl,rfl⟩)) hu' h₀ hG
  · simpa only [zero_mul,sub_zero] using H _ g w _ _ (.inr (.inl ⟨rfl,rfl⟩)) hw' h₁ hG
  · simpa only [one_mul] using H _ h w _ _ (.inr (.inr ⟨rfl,rfl⟩)) hw' h₀ hH

#print axioms heat_window
end Unified.Theory09
