import Unified.ResolveDensity
import Unified.ResolveTruncate

/-! One-sided variation at an almost maximizing probe. Removing c k
is possible when c k ≤ θ g. The error is linear in θ and only uses a
first moment, even for laws without a second moment. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

def penalty (η m : ℝ) := η * (m + 1 - exp (-m))

theorem penalty_lower {η m : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) :
    η*m ≤ penalty η m :=
  mul_le_mul_of_nonneg_left (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hm)]) hη

theorem penalty_add (η m z : ℝ) :
    penalty η (m+z) = penalty η m + η*(z + exp (-m) * (1 - exp (-z))) := by
  rw [penalty,penalty,neg_add,exp_add]
  ring

theorem penalty_remove {η : ℝ} (hη : 0 ≤ η) (m l : ℝ) :
    penalty η (m-l) ≤ penalty η m - η*(1+exp (-m))*l := by
  rw [sub_eq_add_neg,penalty_add,neg_neg]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp l) (mul_nonneg hη (exp_pos (-m)).le)]

def diff (P Q : Law) (g : Probe) := g.result P - g.result Q
def level (P Q : Law) (η : ℝ) (g : Probe) := diff P Q g - penalty η g.mass

variable {P Q : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {q C η S c θ : ℝ} {g k : Probe}

private theorem scalar {x y : ℝ} (hy : 0 ≤ y) (hθ : θ ≤ 1/2) (hx : 0 ≤ x)
    (h : y ≤ θ*x) :
    exp (-(x-y)) - exp (-x) - exp (-x)*y ∈ Icc 0 (2*θ*y) := by
  constructor
  · rw [show -(x-y) = -x+y by ring,exp_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos (-x)).le]
  have h' : y ≤ x-y := by nlinarith
  have h'' : exp (-(x-y)) * x ≤ 2 := by
    rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (x-y)]
  have he : exp (-(x-y)) - exp (-x) - exp (-x)*y ≤
      exp (-(x-y)) * y^2 := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (by linarith : 0 ≤ 1+y)
    have hv := mul_le_mul_of_nonneg_left hu (exp_pos (-(x-y))).le
    rw [← mul_assoc _ (exp (-y)),← exp_add,show -(x-y)+ -y = -x by ring] at hv
    linarith
  refine he.trans ?_
  rcases eq_or_lt_of_le hx with h0|hx'
  · have : y = 0 := by subst x; linarith
    simp [this]
  have hθ' := nonneg_of_mul_nonneg_left (hy.trans h) hx'
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    (by rw [mul_left_comm]; nlinarith)) hy

private theorem smaller (hc : 0 ≤ c) (hθ : θ ≤ 1/2)
    (h : ∀ x, c * k.f x ≤ θ * g.f x) :
    ∃ r : Probe, r.mass = g.mass-c*k.mass ∧
    ∀ μ : State, r.test μ - g.test μ - c*(g.test μ * Gaussian.pair μ k.f) ∈
      Icc 0 (2*θ*c*Gaussian.pair μ k.f) := by
  let r : Probe := ⟨g.f - c • k.f,fun x =>
    sub_nonneg.mpr ((h x).trans (mul_le_of_le_one_left (g.pos x) (by linarith))),
    g.int.sub (k.int.const_mul _)⟩
  refine ⟨r,?_,fun μ => ?_⟩
  · change (∫ x, g.f x - c*k.f x) = _
    rw [integral_sub g.int (k.int.const_mul _),integral_const_mul]
    rfl
  have hp : Gaussian.pair μ r.f = Gaussian.pair μ g.f - c*Gaussian.pair μ k.f := by
    change (∫ x, g.f x - c*k.f x ∂(μ:Measure ℝ)) = _
    rw [integral_sub (g.f.integrable _) ((k.f.integrable _).const_mul _),integral_const_mul]
    rfl
  have hl : c * Gaussian.pair μ k.f ≤ θ * Gaussian.pair μ g.f := by
    rw [Gaussian.pair,Gaussian.pair,← integral_const_mul,← integral_const_mul]
    exact integral_mono ((k.f.integrable _).const_mul _) ((g.f.integrable _).const_mul _) h
  rw [Probe.test,hp,Probe.test,mul_left_comm c,mul_assoc (2*θ)]
  exact scalar (mul_nonneg hc (k.pair_nonneg μ)) hθ (g.pair_nonneg μ) hl

theorem remove_bound (hP : Envelope P q C) (hQ : Envelope Q q C) (hq : 1 ≤ q)
    (hη : 0 ≤ η) (hs : ∀ r, level P Q η r ≤ S) (hc : 0 < c) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (h : ∀ x, c * k.f x ≤ θ * g.f x) :
    rate P g k 1 - rate Q g k 1 ≤
      (S-level P Q η g)/c + (2*θ*C-η*(1+exp (-g.mass))) * k.mass := by
  obtain ⟨r,hr,he⟩ := smaller hc.le ht' h
  obtain ⟨hi,hp⟩ := hP.linear hq g k
  obtain ⟨hi',hq'⟩ := hQ.linear hq g k
  have hp' := integral_nonneg (μ:=P) fun μ => (he μ).1
  rw [integral_sub ((r.integrable P).sub' (g.integrable P)) (hi.const_mul _),
    integral_sub (r.integrable P) (g.integrable P),integral_const_mul,hp] at hp'
  have hl := hQ.linear hq Probe.zero k
  have hz : Probe.zero.test = fun _ => (1:ℝ) := by
    funext μ
    change exp (-(∫ _x : ℝ, (0:ℝ) ∂(μ:Measure ℝ))) = 1
    simp
  rw [hz] at hl
  simp only [one_mul] at hl
  have hn := integral_mono (μ:=Q) (((r.integrable Q).sub' (g.integrable Q)).sub'
    (hi'.const_mul c)) (hl.1.const_mul (2*θ*c)) (fun μ => (he μ).2)
  simp only [integral_sub ((r.integrable Q).sub' (g.integrable Q)) (hi'.const_mul c),
    integral_sub (r.integrable Q) (g.integrable Q),integral_const_mul,hq',hl.2] at hn
  have hs' := hs r
  rw [level,diff,hr] at hs'
  rw [← sub_le_iff_le_add,le_div_iff₀ hc,level,diff]
  unfold Probe.result at *
  linarith only [hp',hn,hs',penalty_remove hη g.mass (c*k.mass),
    mul_le_mul_of_nonneg_left (hQ.rate_le Probe.zero k zero_lt_one hq)
      (show 0 ≤ 2*θ*c by positivity)]

end Unified.Resolve
