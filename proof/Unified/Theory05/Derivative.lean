import Unified.Theory05.Global
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Theory05
open Real
set_option maxHeartbeats 1600000

def gauss (t : ℝ) := exp (-t^2/2)
def ratio (w t : ℝ) := w*gauss t/(1+w*gauss t)
def slope (h w t : ℝ) := (2*h-1)+h*ratio w t
def variance (h w t : ℝ) := h*ratio w t*(1-ratio w t)
def factor (h w t : ℝ) := exp ((2*h-1)*t^2/2-h*log (1+w*gauss t))
def target (p : Params) (h w : ℝ) (s : ℤ) (t : ℝ) :=
  F p (s*p.rho) t (factor h w t) (gauss t)
def secondVector (h w t : ℝ) :=
  Z t (factor h w t) (gauss t) (slope h w t) (variance h w t)

theorem denom_pos {w : ℝ} (hw : -1 < w) (t : ℝ) : 0 < 1+w*gauss t := by
  have hg : 0 < gauss t := exp_pos _
  have h1 : gauss t ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  linarith [mul_lt_mul_of_pos_right hw hg]

theorem dg (t : ℝ) : HasDerivAt gauss (-t*gauss t) t := by
  have H := (((hasDerivAt_id' t).pow 2).neg.div_const 2).exp
  convert H using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.neg_apply,gauss, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

theorem da {w : ℝ} (hw : -1 < w) (h t : ℝ) :
    HasDerivAt (slope h w) (-t*variance h w t) t := by
  have h0 := (denom_pos hw t).ne'
  have H := (dg t).const_mul w
  have hq := (H.div (H.const_add 1) h0).const_mul h
  convert hq.const_add (2*h-1) using 1
  · rfl
  · simp only [variance,ratio]
    field_simp
    ring

theorem dfactor {w : ℝ} (hw : -1 < w) (h t : ℝ) :
    HasDerivAt (factor h w) (t*slope h w t*factor h w t) t := by
  have hu := (((dg t).const_mul w).const_add 1).log (denom_pos hw t).ne'
  have hy := (((hasDerivAt_id' t).pow 2).const_mul (2*h-1)).div_const 2
  convert (hy.sub (hu.const_mul h)).exp using 1
  · rfl
  · simp only [Pi.pow_apply,factor,slope,ratio,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

def poly0 (p : Params) (θ t : ℝ) := 1-p.lam*(t^2-2*p.b*θ*t+p.b*θ^2)
def poly1 (p : Params) (θ t : ℝ) := -p.lam*(2*t-2*p.b*θ)
def first (p : Params) (h w : ℝ) (s : ℤ) (t : ℝ) :=
  let θ := s*p.rho
  let a := slope h w t
  let W := factor h w t
  let g := gauss t
  (poly1 p θ t + poly0 p θ t*(t*a))*W +
    (2*p.B*t + (p.A+p.B*t^2)*(t*(a-1)))*(W*g)

theorem dp (p : Params) (θ t : ℝ) :
    HasDerivAt (poly0 p θ) (poly1 p θ t) t := by
  have H := ((hasDerivAt_id' t).pow 2).sub ((hasDerivAt_id' t).const_mul (2*p.b*θ))
  convert ((H.add_const (p.b*θ^2)).const_mul p.lam).const_sub 1 using 1
  · rfl
  · simp only [poly1,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

theorem dwg {w : ℝ} (hw : -1 < w) (h t : ℝ) :
    HasDerivAt (fun x => factor h w x*gauss x)
      (t*(slope h w t-1)*(factor h w t*gauss t)) t := by
  convert (dfactor hw h t).mul (dg t) using 1
  ring

theorem dtarget {w : ℝ} (hw : -1 < w) (p : Params) (h : ℝ) (s : ℤ) (t : ℝ) :
    HasDerivAt (target p h w s) (first p h w s t) t := by
  have hq := (((hasDerivAt_id' t).pow 2).const_mul p.B).const_add p.A
  have H := ((dp p (s*p.rho) t).mul (dfactor hw h t)).add (hq.mul (dwg hw h t))
  convert H using 1
  · ext x
    simp only [Pi.pow_apply,target,F,poly0,Pi.add_apply,Pi.mul_apply]
    ring
  · simp only [Pi.pow_apply,first,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

theorem dfirst {w : ℝ} (hw : -1 < w) (p : Params) (h : ℝ) (s : ℤ) (t : ℝ) :
    HasDerivAt (first p h w s) (eval s (L p (secondVector h w t))) t := by
  let θ := (s:ℝ)*p.rho
  have ht := hasDerivAt_id' t
  have hp := ((ht.const_mul 2).sub_const (2*p.b*θ)).const_mul (-p.lam)
  have hq := ((ht.pow 2).const_mul p.B).const_add p.A
  have hleft := (hp.add ((dp p θ t).mul (ht.mul (da hw h t)))).mul (dfactor hw h t)
  have hright := ((ht.const_mul (2*p.B)).add
    (hq.mul (ht.mul ((da hw h t).sub_const 1)))).mul (dwg hw h t)
  convert hleft.add hright using 1
  · rfl
  · simp only [Pi.pow_apply,eval,L,secondVector,Z,poly0,poly1,θ,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    Pi.add_apply,Pi.mul_apply]
    ring

theorem checks_of_contact {w : ℝ} (hw : -1 < w) {p : Params} {h : ℝ} {s : ℤ}
    {xs : List Sample}
    (hc : ∀ x ∈ xs, Contact p s (target p h w s) (secondVector h w) x) :
    Checks p s (target p h w s) (secondVector h w) xs := by
  have hd : deriv (target p h w s) = first p h w s :=
    funext fun t => (dtarget hw p h s t).deriv
  refine ⟨fun t => (dtarget hw p h s t).differentiableAt, ?_, ?_, hc⟩
  · rw [hd]
    exact fun t => (dfirst hw p h s t).differentiableAt
  · rw [hd]
    exact fun t => (dfirst hw p h s t).deriv

#print axioms checks_of_contact
end Theory05
