import Unified.Theory05.Entry

noncomputable section
namespace Theory05.Fixed
open Theory05
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Coeff where
  lam : Interval
  b : Interval
  A : Interval
  B : Interval
  rho : Interval

structure Fields where
  t : Interval
  g : Interval
  W : Interval
  a : Interval
  v : Interval

def compatible (q : Coeff) (p : Params) :=
  inside q.lam p.lam ∧ inside q.b p.b ∧ inside q.A p.A ∧ inside q.B p.B ∧ inside q.rho p.rho

def linear (q : Coeff) (x₀ x₁ x₂ x₃ x₄ : Interval) : Triple Interval :=
  let c := mul (mul (mul (point 2) q.lam) q.b) q.rho
  let k := mul (mul (neg q.lam) q.b) (mul q.rho q.rho)
  ⟨add (add (sub x₀ (mul q.lam x₂)) (mul q.A x₃)) (mul q.B x₄),mul c x₁,mul k x₀⟩

theorem point_mem (n : ℤ) : inside (point n) (n:ℝ) := by
  rw [scaled]
  simp only [point,Int.cast_mul,le_refl,and_self]

theorem neg_mem {x : ℝ} {a : Interval} (ha : inside a x) : inside (neg a) (-x) := by
  rw [scaled] at *
  simp only [neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

theorem linear_mem {q p} (hc : compatible q p)
    {i₀ i₁ i₂ i₃ i₄ : Interval} {x : Five}
    (h₀ : inside i₀ x.x0) (h₁ : inside i₁ x.x1) (h₂ : inside i₂ x.x2)
    (h₃ : inside i₃ x.x3) (h₄ : inside i₄ x.x4) :
    encloses (linear q i₀ i₁ i₂ i₃ i₄) (L p x) := by
  obtain ⟨hl,hb,hA,hB,hr⟩ := hc
  have h2 : inside (point 2) 2 := by simpa using point_mem 2
  refine ⟨add_mem (add_mem (sub_mem h₀ (mul_mem hl h₂)) (mul_mem hA h₃)) (mul_mem hB h₄),
    mul_mem (mul_mem (mul_mem (mul_mem h2 hl) hb) hr) h₁,?_⟩
  simp only [L,pow_two]
  exact mul_mem (mul_mem (mul_mem (neg_mem hl) hb) (mul_mem hr hr)) h₀

def firstI (q : Coeff) (r : Fields) :=
  let y := mul r.t r.t
  linear q r.W (mul r.t r.W) (mul y r.W) (mul r.W r.g) (mul (mul y r.W) r.g)

def secondI (q : Coeff) (r : Fields) :=
  let y := mul r.t r.t
  let j := sub r.a (point 1)
  let P := add r.a (mul y (sub (mul r.a r.a) r.v))
  let Q := add j (mul y (sub (mul j j) r.v))
  linear q (mul r.W P) (mul (mul r.t r.W) (add (mul (point 2) r.a) P))
    (mul r.W (add (point 2) (mul y (add (mul (point 4) r.a) P))))
    (mul (mul r.W r.g) Q)
    (mul (mul r.W r.g) (add (point 2) (mul y (add (mul (point 4) j) Q))))

def base (r : Fields) (h w t : ℝ) :=
  inside r.t t ∧ inside r.W (factor h w t) ∧ inside r.g (gauss t)

def full (r : Fields) (h w t : ℝ) :=
  base r h w t ∧ inside r.a (slope h w t) ∧ inside r.v (variance h w t)

theorem first_mem {p q r h w t} (hc : compatible q p) (hr : base r h w t) :
    encloses (firstI q r) (L p (X t (factor h w t) (gauss t))) := by
  obtain ⟨ht,hW,hg⟩ := hr
  have hy := mul_mem ht ht
  apply linear_mem hc
  all_goals simp only [X,pow_two]
  · exact hW
  · exact mul_mem ht hW
  · exact mul_mem hy hW
  · exact mul_mem hW hg
  · exact mul_mem (mul_mem hy hW) hg

theorem second_mem {p q r h w t} (hc : compatible q p) (hr : full r h w t) :
    encloses (secondI q r) (L p (secondVector h w t)) := by
  obtain ⟨⟨ht,hW,hg⟩,ha,hv⟩ := hr
  have h1 : inside (point 1) 1 := by simpa using point_mem 1
  have h2 : inside (point 2) 2 := by simpa using point_mem 2
  have h4 : inside (point 4) 4 := by simpa using point_mem 4
  have hy := mul_mem ht ht
  have hj := sub_mem ha h1
  have hP := add_mem ha (mul_mem hy (sub_mem (mul_mem ha ha) hv))
  have hQ := add_mem hj (mul_mem hy (sub_mem (mul_mem hj hj) hv))
  apply linear_mem hc
  all_goals simp only [secondVector,Z,pow_two]
  · exact mul_mem hW hP
  · exact mul_mem (mul_mem ht hW) (add_mem (mul_mem h2 ha) hP)
  · exact mul_mem hW (add_mem h2 (mul_mem hy (add_mem (mul_mem h4 ha) hP)))
  · exact mul_mem (mul_mem hW hg) hQ
  · exact mul_mem (mul_mem hW hg) (add_mem h2 (mul_mem hy (add_mem (mul_mem h4 hj) hQ)))

def sample (q : Coeff) (r R : Fields) (h w t : ℝ) : Sample :=
  ⟨t,factor h w t,gauss t,secondVector h w t,pair (firstI q r) (secondI q R)⟩

theorem sample_inputs {p q r R h w t} (hc : compatible q p) (hr : base r h w t)
    (hR : ∀ u : ℝ, |u-t| ≤ 1/128 → full R h w u) :
    Inputs p h w (sample q r R h w t) :=
  ⟨rfl,rfl,_,_,rfl,first_mem hc hr,fun u hu => second_mem hc (hR u hu)⟩

#print axioms sample_inputs
end Theory05.Fixed
