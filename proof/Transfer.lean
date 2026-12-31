import Barrier
noncomputable section
namespace CertSign
open Real MeasureTheory Set
set_option maxHeartbeats 1900000

def D (J : ℝ → ℝ) (v : ℝ) := v*(1-v)*deriv J v - 6*v*J v
def den (v s : ℝ) := 1-v+v*exp s
def arg (v s : ℝ) := v*exp s/den v s
def shift (J : ℝ → ℝ) (v s : ℝ) := (den v s)⁻¹ ^ 6 * J (arg v s)
def R (p d : ℝ) (J : ℝ → ℝ) (v : ℝ) :=
  J v - ∫ s in Ioi (0:ℝ), K p d s * shift (D J) v s

variable {v : ℝ} {J : ℝ → ℝ}
theorem den_pos (hv : v ∈ Icc (0:ℝ) 1) (s : ℝ) : 0 < den v s := by
  unfold den
  rcases hv.1.eq_or_lt with h|h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (mul_pos h (exp_pos _))

theorem arg_mem (hv : v ∈ Icc (0:ℝ) 1) (s : ℝ) : arg v s ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (mul_nonneg hv.1 (exp_pos _).le) (den_pos hv s).le,
    (div_le_iff₀ (den_pos hv s)).mpr ?_⟩
  unfold den
  linarith [hv.2]

theorem shift_deriv (hv : v ∈ Icc (0:ℝ) 1) (hJ : Differentiable ℝ J) (s : ℝ) :
    HasDerivAt (shift J v) (shift (D J) v s) s := by
  have h1 := (Real.hasDerivAt_exp s).const_mul v
  have hd : HasDerivAt (den v) (v * exp s) s := h1.const_add (1-v)
  have he := (den_pos hv s).ne'
  have ha : HasDerivAt (arg v) (arg v s*(1-arg v s)) s := by
    convert h1.div hd he using 1 <;> try rfl
    unfold arg
    field_simp
    <;> ring
  have hf := ((hd.inv he).fun_pow 6).mul ((hJ (arg v s)).hasDerivAt.comp s ha)
  convert hf using 1 <;> try rfl
  simp only [shift,D,Function.comp_apply,arg,Nat.cast_ofNat,Pi.inv_apply,show 6-1 = (5:ℕ) by decide,inv_pow]
  field_simp
  <;> ring

theorem transfer {p d κ : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hJ : ContDiff ℝ 1 J) (hκ : κ ≤ p/d)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ J t)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, D J t ≤ κ * J t)
    (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ R p d J v := by
  have h1 : Continuous (den v) := by unfold den; fun_prop
  have h2 : Continuous (arg v) := (continuous_const.mul Real.continuous_exp).div h1
    (fun s => (den_pos hv s).ne')
  have h3 : Continuous (D J) := by
    have hd' : Continuous (deriv J) := hJ.continuous_deriv le_rfl
    have hj := hJ.continuous
    unfold D
    fun_prop
  have h4 : Continuous (shift (D J) v) :=
    ((h1.inv₀ (fun s => (den_pos hv s).ne')).pow 6).mul (h3.comp h2)
  have hh := comparison hd hp (shift_deriv hv (hJ.differentiable (by simp))) h4
    (fun s => mul_nonneg (by have := den_pos hv s; positivity) (hn _ (arg_mem hv s)))
    (fun s => by
      unfold shift
      rw [mul_left_comm (p/d)]
      exact mul_le_mul_of_nonneg_left
        ((ht _ (arg_mem hv s)).trans (mul_le_mul_of_nonneg_right hκ (hn _ (arg_mem hv s))))
        (by have := den_pos hv s; positivity))
  have hz : shift J v 0 = J v := by simp [shift,arg,den]
  rw [hz] at hh
  exact sub_nonneg.mpr hh

#print axioms transfer
end CertSign
