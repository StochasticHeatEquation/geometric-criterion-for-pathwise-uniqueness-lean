import Unified.CoupleCoefficients
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Exact scalar regularization power, needed in the finite-system
convex Laplace comparison. No stochastic comparison is asserted here. -/
noncomputable section
open Set Real Filter Topology
open scoped BigOperators
namespace Unified.Local16.DotCoefficient14

def raw (ξ γ r : ℝ) : ℝ := (r+ξ)^γ-ξ^γ

def power (ξ γ α r : ℝ) : ℝ := (raw ξ γ r)^α

def rawD (ξ γ r : ℝ) : ℝ := γ*(r+ξ)^(γ-1)

def rawDD (ξ γ r : ℝ) : ℝ := γ*(γ-1)*(r+ξ)^(γ-2)

def powerD (ξ γ α r : ℝ) : ℝ := α*(raw ξ γ r)^(α-1)*rawD ξ γ r

def powerDD (ξ γ α r : ℝ) : ℝ :=
  α*((α-1)*(raw ξ γ r)^(α-2)*(rawD ξ γ r)^2+
       (raw ξ γ r)^(α-1)*rawDD ξ γ r)

variable {ξ γ α r : ℝ}

theorem raw_zero : raw ξ γ 0 = 0 := by simp [raw]

theorem raw_nonneg (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hr : 0 ≤ r) : 0 ≤ raw ξ γ r := by
  unfold raw
  exact sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (by linarith) hγ)

theorem raw_pos (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 < r) : 0 < raw ξ γ r := by
  unfold raw
  exact sub_pos.mpr (Real.rpow_lt_rpow hξ.le (by linarith) hγ)

theorem power_zero (ha : 0 < α) : power ξ γ α 0 = 0 := by
  rw [power,raw_zero,Real.zero_rpow ha.ne']

theorem raw_deriv (hξ : 0 < ξ) (hr : 0 < r) :
    HasDerivAt (raw ξ γ) (rawD ξ γ r) r := by
  have h : HasDerivAt (fun z : ℝ => z+ξ) 1 r := (hasDerivAt_id r).add_const ξ
  change HasDerivAt (fun z : ℝ => (z+ξ)^γ-ξ^γ) (γ*(r+ξ)^(γ-1)) r
  simpa only [one_mul] using
    (h.rpow_const (p:=γ) (Or.inl (show r+ξ ≠ 0 by positivity))).sub_const (ξ^γ)

theorem rawD_deriv (hξ : 0 < ξ) (hr : 0 < r) :
    HasDerivAt (rawD ξ γ) (rawDD ξ γ r) r := by
  have h : HasDerivAt (fun z : ℝ => z+ξ) 1 r := (hasDerivAt_id r).add_const ξ
  have h' := (h.rpow_const (p:=γ-1) (Or.inl (show r+ξ ≠ 0 by positivity))).const_mul γ
  have he : γ-1-1 = γ-2 := by ring
  change HasDerivAt (fun z : ℝ => γ*(z+ξ)^(γ-1)) (γ*(γ-1)*(r+ξ)^(γ-2)) r
  simpa only [one_mul,he,mul_assoc] using h'

theorem power_deriv (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 < r) :
    HasDerivAt (power ξ γ α) (powerD ξ γ α r) r := by
  convert (raw_deriv (γ:=γ) hξ hr).rpow_const (p:=α)
      (Or.inl (raw_pos hξ hγ hr).ne') using 1
  · rfl
  · unfold powerD
    ring

theorem powerD_deriv (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 < r) :
    HasDerivAt (powerD ξ γ α) (powerDD ξ γ α r) r := by
  have h := ((raw_deriv (γ:=γ) hξ hr).rpow_const (p:=α-1)
    (Or.inl (raw_pos hξ hγ hr).ne')).mul (rawD_deriv (γ:=γ) hξ hr)
  have he : α-1-1 = α-2 := by ring
  convert h.const_mul α using 1
  · funext z
    simp only [powerD,Pi.mul_apply]
    ring
  · unfold powerDD
    rw [he]
    ring

/-- Factored, nonnegative second derivative, valid at every strictly
positive r. At the endpoint r=0 continuity suffices. -/
theorem powerDD_factor (hξ : 0 < ξ) (hγ : 0 < γ) (hr : 0 < r) :
    powerDD ξ γ α r =
      α*γ*(raw ξ γ r)^(α-2)*(r+ξ)^(γ-2)*
        ((α*γ-1)*(r+ξ)^γ+(1-γ)*ξ^γ) := by
  have hq : 0 < r+ξ := by positivity
  have hb : 0 < raw ξ γ r := raw_pos hξ hγ hr
  have hb' : (raw ξ γ r)^(α-1) = (raw ξ γ r)^(α-2)*raw ξ γ r := by
    rw [show α-1 = (α-2)+1 by ring,Real.rpow_add hb,Real.rpow_one]
  have hq' : (r+ξ)^(γ-1)*(r+ξ)^(γ-1) = (r+ξ)^(γ-2)*(r+ξ)^γ := by
    rw [← Real.rpow_add hq,← Real.rpow_add hq]
    congr 1
    ring
  unfold powerDD rawD rawDD
  rw [hb']
  calc
    _ = α*((α-1)*(raw ξ γ r)^(α-2)*γ*γ*
        ((r+ξ)^(γ-1)*(r+ξ)^(γ-1))+
        (raw ξ γ r)^(α-2)*raw ξ γ r*γ*(γ-1)*(r+ξ)^(γ-2)) := by ring
    _ = _ := by rw [hq']; unfold raw; ring

theorem powerDD_nonneg (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hag : 1 ≤ α*γ) (hr : 0 < r) :
    0 ≤ powerDD ξ γ α r := by
  rw [powerDD_factor hξ hγ hr]
  have hb := raw_nonneg hξ hγ.le hr.le
  have hk : 0 ≤ α*γ-1 := sub_nonneg.mpr hag
  have hz : 0 ≤ 1-γ := sub_nonneg.mpr hγ1
  positivity

theorem power_continuous (ha : 0 ≤ α) (hγ : 0 ≤ γ) :
    Continuous (power ξ γ α) := by
  unfold power raw
  exact Real.continuous_rpow_const ha |>.comp
    ((Real.continuous_rpow_const hγ |>.comp (continuous_id.add continuous_const)).sub continuous_const)

theorem power_convex (hξ : 0 < ξ) (ha : 1 < α) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hag : 1 ≤ α*γ) : ConvexOn ℝ (Ici 0) (power ξ γ α) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f':=powerD ξ γ α) (f'':=powerDD ξ γ α)
    (convex_Ici (0:ℝ)) (power_continuous (zero_lt_one.trans ha).le hγ.le).continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (power_deriv hξ hγ hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (powerD_deriv hξ hγ hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact powerDD_nonneg hξ ha hγ hγ1 hag hx

theorem power_convex_original (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) : ConvexOn ℝ (Ici 0) (power ξ γ α) := by
  have hα : 0 < α := zero_lt_one.trans ha.1
  have hγ : 0 < γ := (one_div_pos.mpr hα).trans_le hg.1
  exact power_convex hξ ha.1 hγ hg.2.le (by rw [mul_comm]; exact (div_le_iff₀ hα).mp hg.1)

#print axioms powerDD_factor
#print axioms power_convex_original
end Unified.Local16.DotCoefficient14
