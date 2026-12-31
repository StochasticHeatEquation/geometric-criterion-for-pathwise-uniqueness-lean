import Unified.Laplace30.Integrate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact derivatives with both parameter endpoints. No division by
the shifted power at zero is used in the Gaussian case. -/

open Real Filter Set
open scoped Topology
noncomputable section
namespace Unified.Laplace30

def gap (ξ γ r : ℝ) := (r + ξ)^γ - ξ^γ
def rate (ξ α γ r : ℝ) := (gap ξ γ r)^α
def first (ξ α γ r : ℝ) :=
  γ * (r + ξ)^(γ-1) * α * (gap ξ γ r)^(α-1)
def second (ξ α γ r : ℝ) :=
  α * γ * (r+ξ)^(γ-2) * (gap ξ γ r)^(α-2) *
    ((α*γ - 1) * (r+ξ)^γ + (1-γ) * ξ^γ)

variable {ξ α γ r : ℝ}

theorem gap_pos (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 < r) : 0 < gap ξ γ r :=
  sub_pos.mpr (Real.rpow_lt_rpow hξ.le (by linarith) hγ)

theorem gap_nn (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 ≤ r) : 0 ≤ gap ξ γ r :=
  sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (by linarith) hγ.le)

theorem gap_deriv (hx : 0 < r + ξ) :
    HasDerivAt (gap ξ γ) (γ * (r+ξ)^(γ-1)) r := by
  have H := (((hasDerivAt_id' r).add_const ξ).rpow_const (p := γ) (Or.inl hx.ne')).sub_const (ξ^γ)
  rw [one_mul] at H
  exact H

theorem rate_deriv (ha : 1 < α) (hx : 0 < r + ξ) :
    HasDerivAt (rate ξ α γ) (first ξ α γ r) r :=
  (gap_deriv (γ := γ) hx).rpow_const (Or.inr ha.le)

theorem first_deriv (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 ≤ r) (he : 0 < r ∨ α = 2) :
    HasDerivAt (first ξ α γ) (second ξ α γ r) r := by
  have hx := add_pos_of_nonneg_of_pos hr hξ
  have hd : gap ξ γ r ≠ 0 ∨ 1 ≤ α-1 :=
    he.imp (fun h => (gap_pos hξ hγ h).ne') (fun h => by linarith)
  have e : (gap ξ γ r)^(α-1) = (gap ξ γ r)^(α-2) * gap ξ γ r := by
    rcases he with h | rfl
    · rw [← Real.rpow_add_one (gap_pos hξ hγ h).ne', show α-2+1 = α-1 by ring]
    · norm_num [Real.rpow_zero, Real.rpow_one]
  have ef : (r+ξ)^(γ-1) * (r+ξ)^(γ-1) = (r+ξ)^(γ-2) * (r+ξ)^γ := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, show γ-1+(γ-1) = γ-2+γ by ring]
  have H := (((((hasDerivAt_id' r).add_const ξ).rpow_const (p := γ-1)
    (Or.inl hx.ne')).const_mul γ).mul_const α).mul
      ((gap_deriv (γ := γ) hx).rpow_const hd)
  convert H using 1
  · rfl
  unfold second
  rw [show γ-1-1 = γ-2 by ring, show α-1-1 = α-2 by ring, e]
  calc
    _ = α * γ * (gap ξ γ r)^(α-2) *
        ((γ-1) * (r+ξ)^(γ-2) * gap ξ γ r +
         (α-1)*γ*((r+ξ)^(γ-2) * (r+ξ)^γ)) := by unfold gap; ring
    _ = _ := by rw [← ef]; ring

theorem first_cont (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ) :
    ContinuousOn (first ξ α γ) (Icc 0 r) := by
  have hx : ContinuousOn (fun x : ℝ => x+ξ) (Icc 0 r) := by fun_prop
  have hp (x : ℝ) (h : x ∈ Icc 0 r) : 0 < x + ξ :=
    add_pos_of_nonneg_of_pos h.1 hξ
  have hc : ContinuousOn (gap ξ γ) (Icc 0 r) :=
    (hx.rpow_const (fun x _ => Or.inr hγ.le)).sub continuousOn_const
  exact (((continuousOn_const.mul (hx.rpow_const
    (fun x h => Or.inl (hp x h).ne'))).mul continuousOn_const).mul
      (hc.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr ha.le))))

theorem rate_cont (hξ : 0 < ξ) (ha : 1 < α) :
    ContinuousOn (rate ξ α γ) (Icc 0 r) := by
  intro x hx
  exact (rate_deriv ha (add_pos_of_nonneg_of_pos hx.1 hξ)).continuousAt.continuousWithinAt

theorem first_nn (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ) (hr : 0 ≤ r) :
    0 ≤ first ξ α γ r := by
  have hg := gap_nn hξ hγ hr
  have hx := add_pos_of_nonneg_of_pos hr hξ
  have ha0 : 0 < α := by linarith
  unfold first
  positivity

theorem second_nn (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ)
    (hl : 1 ≤ α*γ) (hu : γ < 1) (hr : 0 ≤ r) :
    0 ≤ second ξ α γ r := by
  have hg := gap_nn hξ hγ hr
  have hx := add_pos_of_nonneg_of_pos hr hξ
  have ha0 : 0 < α := by linarith
  have h1 := sub_nonneg.mpr hl
  have h2 := sub_pos.mpr hu
  unfold second
  positivity

theorem second_eq (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 ≤ r) (_he : 0 < r ∨ α = 2) :
    second ξ α γ r =
      α*γ*(α*γ-1) * (r+ξ)^(-(2-α*γ)) * (1 / (1-ξ^γ/(r+ξ)^γ)^(2-α)) +
      α*γ*(1-γ)*ξ^γ * (r+ξ)^(-(2-α*γ+γ)) * (1 / (1-ξ^γ/(r+ξ)^γ)^(2-α)) := by
  have hx := add_pos_of_nonneg_of_pos hr hξ
  have hxg := Real.rpow_pos_of_pos hx γ
  have hq : 0 ≤ 1-ξ^γ/(r+ξ)^γ :=
    sub_nonneg.mpr ((div_le_one hxg).mpr (Real.rpow_le_rpow hξ.le (by linarith) hγ.le))
  have e : gap ξ γ r = (r+ξ)^γ * (1-ξ^γ/(r+ξ)^γ) := by
    unfold gap
    field_simp
  have e' : (gap ξ γ r)^(α-2) =
      (r+ξ)^(γ*(α-2)) * (1 / (1-ξ^γ/(r+ξ)^γ)^(2-α)) := by
    rw [e, Real.mul_rpow hxg.le hq, Real.rpow_mul hx.le γ (α-2),
      show 2-α = -(α-2) by ring, Real.rpow_neg hq, one_div, inv_inv]
  have e1 : (r+ξ)^(γ-2) * (r+ξ)^(γ*(α-2)) * (r+ξ)^γ = (r+ξ)^(-(2-α*γ)) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have e2 : (r+ξ)^(γ-2) * (r+ξ)^(γ*(α-2)) = (r+ξ)^(-(2-α*γ+γ)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  unfold second
  rw [e', ← e1, ← e2]
  ring

theorem rate_second_at (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ)
    (hr : 0 ≤ r) (he : 0 < r ∨ α = 2) :
    deriv (deriv (rate ξ α γ)) r = second ξ α γ r := by
  have H : deriv (rate ξ α γ) =ᶠ[𝓝 r] first ξ α γ := by
    filter_upwards [lt_mem_nhds (show -ξ < r by linarith)] with x hx
    exact (rate_deriv ha (show 0 < x+ξ by linarith)).deriv
  exact H.deriv_eq.trans (first_deriv hξ hγ hr he).deriv

theorem gaussian_right_limit (hξ : 0 < ξ) (hγ : 0 < γ) :
    Tendsto (deriv (deriv (rate ξ 2 γ))) (𝓝[>] (0:ℝ)) (𝓝 (second ξ 2 γ 0)) := by
  have hc : ContinuousAt (second ξ 2 γ) 0 := by
    have hp : ContinuousAt (fun x : ℝ => x+ξ) 0 := by fun_prop
    have hh := hp.rpow_const (p := γ-2) (Or.inl (by simpa using hξ.ne'))
    have hh' := hp.rpow_const (p := γ) (Or.inr hγ.le)
    unfold second
    simp only [sub_self, Real.rpow_zero]
    exact ((continuousAt_const.mul hh).mul continuousAt_const).mul
      ((continuousAt_const.mul hh').add continuousAt_const)
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rate_second_at hξ (by norm_num : (1:ℝ) < 2) hγ (le_of_lt hr) (Or.inr rfl)).symm

end Unified.Laplace30
