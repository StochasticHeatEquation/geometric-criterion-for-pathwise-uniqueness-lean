import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Conditional scalar calculations for the localized increment.
The conditional law on a cut must supply the data in Cut. In particular,
the decay factor in 'rate' is not a consequence of the scalar lemmas.
-/

open MeasureTheory

noncomputable section
namespace DotIntegrals.Localized

def loss (x : ℝ) := 1 - Real.exp (-x)

theorem loss_mono : Monotone loss := by
  intro x y h
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1

theorem loss_le (x : ℝ) : loss x ≤ x := by
  unfold loss
  linarith [Real.add_one_le_exp (-x)]

theorem loss_subadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss (x + y) ≤ loss x + loss y := by
  have h1 : Real.exp (-x) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx)
  have h2 : Real.exp (-y) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hy)
  unfold loss
  rw [neg_add,Real.exp_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Add the remote initial increment first. The second exponential must
refer to the elevated lower solution. -/
theorem remote_first (base outer full rest : ℝ) (h : outer ≤ full) :
    Real.exp (-base) * loss (outer + rest) ≤
      Real.exp (-base) * loss full + Real.exp (-(base + full)) * loss rest := by
  calc
    _ ≤ Real.exp (-base) * loss (full + rest) :=
      mul_le_mul_of_nonneg_left (loss_mono (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      unfold loss
      rw [neg_add,Real.exp_add,neg_add,Real.exp_add]
      ring

theorem remove_penalty (base inner outer penalty : ℝ)
    (hi : 0 ≤ inner) (ho : 0 ≤ outer) (hp : 0 ≤ penalty) :
    Real.exp (-base) * loss (inner + outer + penalty) ≤
      Real.exp (-base) * loss inner + Real.exp (-base) * loss outer +
        Real.exp (-base) * penalty := by
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [loss_subadd inner outer hi ho,
    loss_subadd (inner+outer) penalty (by linarith) hp,loss_le penalty]

theorem chord (A z F FA Fz : ℝ) (hA : 0 < A) (hz : 0 ≤ z)
    (hsmall : FA ≤ F / 2)
    (hc : Fz ≤ (1-z/A)*F + (z/A)*FA) :
    4 * (1/(8*A)) * (F*z) ≤ F-Fz := by
  calc
    _ = z/A * (F/2) := by field_simp; ring
    _ ≤ z/A * (F-FA) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hz hA.le)
    _ ≤ _ := by linarith

/-- The lower Laplace transform, total initial increment and outer loss
for a given start and remaining time. There is no upper bound on z. -/
structure Node where
  F : ℝ
  z : ℝ
  D : ℝ
  hF : 0 ≤ F
  hz : 0 ≤ z

universe u w

/-- For one cut, Q is the lower future Laplace function, far and near
are the weighted far increment and a weighted upper bound for the
remaining increment. cost is the conditional outer loss. The probability
law can vary with the start. -/
structure Cut {I : Type u} (x : Node) (y : I → Node) (δ c : ℝ) where
  Ω : Type w
  [m : MeasurableSpace Ω]
  P : Measure Ω
  nextNode : Ω → I
  Q : Ω → ℝ
  far : Ω → ℝ
  near : Ω → ℝ
  cost : Ω → ℝ
  K : ℝ
  q : ℝ
  hK : 0 ≤ K
  rate : K*q ≤ c
  iQ : Integrable Q P
  iFar : Integrable far P
  iNear : Integrable near P
  iCost : Integrable cost P
  restart : x.D = ∫ ω, cost ω ∂P
  semigroup : (∫ ω, Q ω ∂P) = x.F
  tail : (∫ ω, far ω ∂P) ≤ q*(x.F*x.z)
  total : (∫ ω, near ω ∂P) ≤ x.F*x.z
  compare : ∀ᵐ ω ∂P,
    cost ω ≤ K * far ω + δ * Q ω + (y (nextNode ω)).D ∧
    (y (nextNode ω)).F ≤ Q ω ∧
    (y (nextNode ω)).F * (y (nextNode ω)).z ≤ near ω

attribute [local instance] Cut.m

theorem Cut.transfer {I : Type u} {x : Node} {y : I → Node} {δ c : ℝ}
    (s : Cut x y δ c) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (ih : ∀ i, (y i).D ≤ B * ((y i).F * (y i).z) + E * (y i).F) :
    x.D ≤ (c+B)*(x.F*x.z) + (δ+E)*x.F := by
  have i1 := s.iFar.const_mul s.K
  have i2 := s.iNear.const_mul B
  have i3 := s.iQ.const_mul (δ+E)
  have i12 : Integrable (fun ω => s.K * s.far ω + B * s.near ω) s.P := i1.add i2
  have h : x.D ≤ ∫ ω, (s.K * s.far ω + B * s.near ω + (δ+E) * s.Q ω) ∂s.P := by
    rw [s.restart]
    apply integral_mono_ae s.iCost (i12.add i3)
    filter_upwards [s.compare] with ω hω
    obtain ⟨a,b,d⟩ := hω
    simp only [Pi.add_apply]
    linarith only [a, ih (s.nextNode ω), mul_le_mul_of_nonneg_left b hE,
      mul_le_mul_of_nonneg_left d hB]
  rw [integral_add i12 i3,integral_add i1 i2,
    integral_const_mul,integral_const_mul,integral_const_mul,s.semigroup] at h
  have h1 := mul_le_mul_of_nonneg_left s.tail s.hK
  have h2 := mul_le_mul_of_nonneg_left s.total hB
  have h3 := mul_le_mul_of_nonneg_right s.rate (mul_nonneg x.hF x.hz)
  linarith only [h,h1,h2,h3]

/-- Descend from a finite last cut. Only the last cut depends on the
minimal eta of the finite test list. -/
theorem descend {I : ℕ → Type u} (x : ∀ j, I j → Node) (J : ℕ)
    {τ r b δ : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (step : ∀ j, j < J → ∀ i, Cut (x j i) (x (j+1)) δ (τ * r^(j+1)))
    (last : ∀ i, (x J i).D ≤ b * ((x J i).F * (x J i).z)) :
    ∀ (j n : ℕ), j+n=J → ∀ i,
      (x j i).D ≤ (b+2*τ*r^(j+1)) * ((x j i).F * (x j i).z) +
        ((n:ℝ)*δ) * (x j i).F := by
  intro j n
  induction n generalizing j with
  | zero =>
    intro hj i
    rw [Nat.add_zero] at hj
    subst j
    have h := mul_nonneg (show 0 ≤ 2*τ*r^(J+1) by positivity)
      (mul_nonneg (x J i).hF (x J i).hz)
    simp only [Nat.cast_zero,zero_mul,add_zero]
    linarith only [last i,h]
  | succ n ih =>
    intro hj i
    have h := (step j (by omega) i).transfer
      (B:=b+2*τ*r^(j+1+1)) (E:=(n:ℝ)*δ)
      (by positivity) (by positivity) (ih (j+1) (by omega))
    have hh : τ*r^(j+1) + (b+2*τ*r^(j+1+1)) ≤ b+2*τ*r^(j+1) := by
      rw [pow_succ r (j+1)]
      linarith only [mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2*τ*r^(j+1) by positivity)]
    have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg (x j i).hF (x j i).hz)
    rw [Nat.cast_succ]
    linarith only [h,hh']

theorem close (p : Node) {Fz target penalty b m τ r err : ℝ}
    (hu : p.F ≤ 1) (hm : m ≤ p.F) (hb : 0 ≤ b) (he : 0 ≤ err)
    (hc : 4*b*(p.F*p.z) ≤ p.F-Fz)
    (hdec : p.F-Fz ≤ target + p.D + penalty)
    (ht : p.D ≤ (b+2*τ*r)*(p.F*p.z) + err*p.F)
    (hr : 2*τ*r ≤ b) (hp : penalty ≤ b*(p.F*p.z)) :
    m*b*p.z - err ≤ target := by
  have h1 := mul_le_mul_of_nonneg_right hr (mul_nonneg p.hF p.hz)
  have h2 := mul_le_mul_of_nonneg_left hu he
  have h3 := mul_le_mul_of_nonneg_right hm (mul_nonneg hb p.hz)
  linarith only [hc,hdec,ht,hp,h1,h2,h3]

/-- The conditional scalar conclusion for a single start. All stochastic
inputs, including the short-time error and the comparison at each cut,
are exposed. This does not instantiate the nodes with solutions. -/
theorem localized_conditional {I : ℕ → Type u} (x : ∀ j, I j → Node) (J : ℕ)
    (i : I 0) {τ r A δ m Fz FA target penalty : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hA : 0 < A) (hδ : 0 ≤ δ)
    (small : 2*τ*r ≤ 1/(8*A))
    (step : ∀ j, j < J → ∀ k, Cut (x j k) (x (j+1)) δ (τ * r^(j+1)))
    (last : ∀ k, (x J k).D ≤ (1/(8*A)) * ((x J k).F * (x J k).z))
    (hlower : m ≤ (x 0 i).F) (hupper : (x 0 i).F ≤ 1)
    (hlarge : FA ≤ (x 0 i).F / 2)
    (hconv : Fz ≤ (1-(x 0 i).z/A)*(x 0 i).F + ((x 0 i).z/A)*FA)
    (decomp : (x 0 i).F-Fz ≤ target + (x 0 i).D + penalty)
    (pen : penalty ≤ (1/(8*A))*((x 0 i).F*(x 0 i).z)) :
    m*(1/(8*A))*(x 0 i).z - (J:ℝ)*δ ≤ target := by
  have hb : 0 ≤ 1/(8*A) := by positivity
  have hout := descend x J hτ hr hr' hb hδ step last 0 J (Nat.zero_add J) i
  simp only [Nat.zero_add, pow_one] at hout
  exact close (x 0 i) hupper hlower hb (by positivity)
    (chord A _ _ _ _ hA (x 0 i).hz hlarge hconv) decomp hout small pen

end DotIntegrals.Localized
end
