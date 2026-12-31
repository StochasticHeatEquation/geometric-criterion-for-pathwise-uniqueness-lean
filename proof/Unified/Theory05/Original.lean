import Unified.Theory05.Envelope

noncomputable section
namespace Theory05

structure Params where
  lam : ℝ
  b : ℝ
  A : ℝ
  B : ℝ
  rho : ℝ

structure Five where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ

def X (t W g : ℝ) : Five := ⟨W,t*W,t^2*W,W*g,t^2*W*g⟩

def Z (t W g a v : ℝ) : Five :=
  let P := a+t^2*(a^2-v)
  let Q := (a-1)+t^2*((a-1)^2-v)
  ⟨W*P,t*W*(2*a+P),W*(2+t^2*(4*a+P)),W*g*Q,W*g*(2+t^2*(4*(a-1)+Q))⟩

def L (p : Params) (x : Five) : Triple ℝ :=
  ⟨x.x0-p.lam*x.x2+p.A*x.x3+p.B*x.x4,
    2*p.lam*p.b*p.rho*x.x1,-p.lam*p.b*p.rho^2*x.x0⟩

def corrected (x z : Triple ℝ) : Triple ℝ :=
  ⟨x.a-z.a/131072,x.b-z.b/131072,x.c-z.c/131072⟩

def F (p : Params) (θ t W g : ℝ) : ℝ :=
  (1-p.lam*(t^2-2*p.b*θ*t+p.b*θ^2)+p.A*g+p.B*t^2*g)*W

theorem original (p : Params) (s : ℤ) (t W g : ℝ) :
    eval s (L p (X t W g)) = F p (s*p.rho) t W g := by
  unfold eval L X F
  dsimp
  ring

theorem reflection (p : Params) (s : ℤ) (t W g : ℝ) :
    F p (s*p.rho) (-t) W g = eval (-s) (L p (X t W g)) := by
  rw [original, Int.cast_neg]
  unfold F
  ring

/-- At j=0 the comparison holds for an arbitrary real shift. -/
theorem zero_endpoint (p : Params) (θ t W g : ℝ) (hl : 0 ≤ p.lam)
    (hb : 0 ≤ p.b) (hw : 0 ≤ W) :
    F p θ t W g ≤ eval 0 (L {p with lam := p.lam*(1-p.b), rho := 0} (X t W g)) := by
  rw [original]
  simp only [F, Int.cast_zero]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hl hb) (sq_nonneg (t-θ))) hw]

theorem correction (s : ℤ) (x z : Triple ℝ) :
    eval s (corrected x z) = eval s x - (1/128:ℝ)^2 / 8 * eval s z := by
  simp only [eval, corrected]
  ring

/-- z may be evaluated anywhere in the whole neighboring cell. -/
theorem node_envelope (p : Params) (s : ℤ) (d : ℕ) (t W g : ℝ)
    (z : Five) (q : Node) (hx : encloses q.1 (L p (X t W g)))
    (hz : encloses q.2 (corrected (L p (X t W g)) (L p z))) :
    max 0 (F p (s*p.rho) t W g + (1/128:ℝ)^2 / 8 * max 0 (-eval s (L p z))) ≤
      unitAt d * value d s q := by
  have h := node_bound hx hz d s
  rw [correction, original] at h
  rcases le_total 0 (-eval s (L p z)) with hneg | hpos
  · rw [max_eq_right hneg, mul_neg, ← sub_eq_add_neg]
    exact (max_le_max le_rfl (le_max_right _ _)).trans h
  · rw [max_eq_left hpos, mul_zero, add_zero]
    exact (max_le_max le_rfl (le_max_left _ _)).trans h

#print axioms node_envelope
#print axioms zero_endpoint
#print axioms reflection
end Theory05
