import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic sample-data grid. The counting index starts at 0. -/
noncomputable section
open Filter Topology
namespace Unified.ManyLog

def h (i : ℕ) : ℝ := ((2:ℝ)^i)⁻¹
def unitTime (D : ℝ) (i : ℕ) := h i / D
def eta (b u : ℝ) := u ^ b
def tau (u : ℝ) := u / (1 + |Real.log u|)^2
def step (a b u : ℝ) := (eta b u) ^ (1/a : ℝ)
def count (a b u : ℝ) : ℕ := ⌊tau u / step a b u⌋₊
def band (N : ℕ) := Finset.Icc ((N+1)/2) N

variable {a b u D : ℝ}

theorem unitTime_pos (hd : 0 < D) (i : ℕ) : 0 < unitTime D i := by
  unfold unitTime h
  positivity

theorem unitTime_zero (D : ℝ) : Tendsto (unitTime D) atTop (𝓝 0) := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change Tendsto (fun i : ℕ => ((2:ℝ)^i)⁻¹ / D) atTop (𝓝 0)
  simpa only [one_div,inv_pow,zero_div] using e.div_const D

theorem eta_pos (b : ℝ) (hu : 0 < u) : 0 < eta b u :=
  Real.rpow_pos_of_pos hu b

theorem tau_pos (hu : 0 < u) : 0 < tau u := by
  unfold tau
  positivity

theorem tau_le (hu : 0 < u) : tau u ≤ u := by
  exact div_le_self hu.le (one_le_pow₀ (by linarith [abs_nonneg (Real.log u)]))

theorem step_pos (a b : ℝ) (hu : 0 < u) : 0 < step a b u :=
  Real.rpow_pos_of_pos (eta_pos b hu) _

theorem step_eq (a b : ℝ) (hu : 0 < u) : step a b u = u^(b/a) := by
  unfold step eta
  rw [← Real.rpow_mul hu.le, mul_one_div]

theorem count_step_le (a b : ℝ) (hu : 0 < u) :
    (count a b u : ℝ) * step a b u ≤ tau u :=
  (le_div_iff₀ (step_pos a b hu)).mp
    (Nat.floor_le (div_nonneg (tau_pos hu).le (step_pos a b hu).le))

theorem count_lower (hu : 0 < u) (hj : 1 ≤ count a b u) :
    tau u / step a b u / 2 ≤ (count a b u : ℝ) := by
  have hx : tau u / step a b u < (count a b u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hy : (1:ℝ) ≤ (count a b u : ℝ) := by exact_mod_cast hj
  linarith

theorem count_mass (hu : 0 < u) (hj : 1 ≤ count a b u) :
    tau u * (eta b u)^(1 - 1/a : ℝ) / 2 ≤ (count a b u : ℝ) * eta b u ∧
    (count a b u : ℝ) * eta b u ≤ tau u * (eta b u)^(1 - 1/a : ℝ) := by
  have he := eta_pos b hu
  have hd := step_pos a b hu
  have hupp := (le_div_iff₀ hd).mpr (count_step_le a b hu)
  rw [Real.rpow_sub he, Real.rpow_one]
  change tau u * (eta b u / step a b u) / 2 ≤ (count a b u : ℝ) * eta b u ∧
    (count a b u : ℝ) * eta b u ≤ tau u * (eta b u / step a b u)
  constructor
  · convert mul_le_mul_of_nonneg_right (count_lower hu hj) he.le using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right hupp he.le using 1 <;> ring

theorem count_log_le (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log (count a b u : ℝ) ≤ (b/a) * (1 + |Real.log u|) := by
  have hq := div_pos hb ha
  by_cases hj : count a b u = 0
  · rw [hj,Nat.cast_zero,Real.log_zero]
    positivity
  have hp : (0:ℝ) < count a b u := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hj' := (le_div_iff₀ (step_pos a b hu)).mpr
    ((count_step_le a b hu).trans ((tau_le hu).trans hu1))
  have hl := Real.log_le_log hp hj'
  rw [step_eq a b hu, one_div, Real.log_inv, Real.log_rpow hu] at hl
  rw [abs_of_nonpos (Real.log_nonpos hu.le hu1)]
  linarith

theorem step_over_tau_le {p : ℝ} (hp : 0 < p) (he : b/a - 1 = p*4)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    step a b u / tau u ≤ u^(p*2) * (1 + 1/p)^2 := by
  have hx := Real.rpow_pos_of_pos hu p
  have hn : u^p ≤ 1 := Real.rpow_le_one hu.le hu1 hp.le
  have hl := Real.log_le_rpow_div (inv_nonneg.mpr hu.le) hp
  rw [Real.log_inv,Real.inv_rpow hu.le] at hl
  have hz : |Real.log u| * u^p ≤ 1/p := by
    rw [abs_of_nonpos (Real.log_nonpos hu.le hu1)]
    refine (mul_le_mul_of_nonneg_right hl hx.le).trans_eq ?_
    rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
  have hbnd : (1 + |Real.log u|) * u^p ≤ 1 + 1/p := by
    rw [add_mul,one_mul]
    exact add_le_add hn hz
  calc
    step a b u / tau u = u^(b/a - 1) * (1 + |Real.log u|)^2 := by
      rw [step_eq a b hu, Real.rpow_sub hu, Real.rpow_one,tau,div_div_eq_mul_div]
      ring
    _ = u^(p*2) * ((1 + |Real.log u|) * u^p)^2 := by
      rw [he,show p*4 = p*2 + p*2 by ring,Real.rpow_add hu,Real.rpow_mul hu.le,
        Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbnd 2) (Real.rpow_nonneg hu.le _)

theorem count_tendsto {f : ℕ → ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ∀ i, 0 < f i) (hf0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun i => count a b (f i)) atTop atTop := by
  let p := (b/a - 1)/4
  have hp : 0 < p := div_pos (sub_pos.mpr ((one_lt_div ha).mpr hab)) (by norm_num)
  have he : b/a - 1 = p*4 := by unfold p; ring
  have hlim : Tendsto (fun i => f i ^ (p*2) * (1 + 1/p)^2) atTop (𝓝 0) := by
    have h2 : 0 < p*2 := by positivity
    simpa only [Real.zero_rpow h2.ne',zero_mul] using
      (hf0.rpow_const (p:=p*2) (Or.inr h2.le)).mul_const ((1 + 1/p)^2)
  refine tendsto_atTop.2 (fun n => ?_)
  have hn : 0 < (n:ℝ)+1 := by positivity
  filter_upwards [hf0.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds (one_div_pos.mpr hn))] with i hi hi'
  have hd := step_pos a b (hf i)
  have ht := tau_pos (hf i)
  have hs := (step_over_tau_le hp he (hf i) hi.le).trans_lt hi'
  have hh : (n:ℝ)+1 < tau (f i) / step a b (f i) := by
    rw [lt_div_iff₀ hd,mul_comm]
    simpa only [one_mul] using (div_lt_div_iff₀ ht hn).mp hs
  have hj : tau (f i) / step a b (f i) < (count a b (f i) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcast : (n:ℝ) ≤ (count a b (f i) : ℝ) := by linarith
  exact_mod_cast hcast

theorem grid_eventually (ha : 0 < a) (hab : a < b) (hd : 0 < D) :
    ∀ᶠ i in atTop, 0 < unitTime D i ∧ unitTime D i ≤ 1 ∧ 1 ≤ count a b (unitTime D i) := by
  filter_upwards [(unitTime_zero D).eventually (gt_mem_nhds zero_lt_one),
    (count_tendsto ha hab (unitTime_pos hd) (unitTime_zero D)).eventually
      (eventually_ge_atTop 1)] with i hi hj using ⟨unitTime_pos hd i,hi.le,hj⟩

end Unified.ManyLog
