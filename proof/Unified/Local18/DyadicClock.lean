import Unified.Local18.NearClock
import Mathlib.Analysis.SpecificLimits.Normed

/-! The Laplace-to-clock step of interval-power-survival-proof, with
λ = 2^n/B. The dyadic argument includes j=1 without division by j-1. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Unified.Local18

def probe (B : ℝ) (n : ℕ) := (2:ℝ)^n / B

theorem probe_cover {B H : ℝ} (hh : 0 < H) (hb : H ≤ B) :
    ∃ n, 1 ≤ probe B n * H ∧ probe B n * H ≤ 2 := by
  have bp := hh.trans_le hb
  have he : ∃ n : ℕ, 1 ≤ probe B n * H := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/H) (by norm_num : (1:ℝ) < 2)
    refine ⟨n,?_⟩
    rw [probe,div_mul_eq_mul_div,le_div_iff₀ bp,one_mul]
    exact ((div_lt_iff₀ hh).mp hn).le
  classical
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero =>
    rw [probe,pow_zero,div_mul_eq_mul_div,one_mul,div_le_iff₀ bp]
    linarith
  | succ k =>
    have hn := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
    rw [probe,pow_succ,show (2:ℝ)^k*2/B*H = 2*(probe B k*H) by unfold probe; ring]
    linarith

def clockFactor (d : ℝ) := Real.exp 2 * (1 - (2:ℝ)^(-d))⁻¹

def probeWeight (j l H : ℝ) := Real.exp 2 * l^(j-1) *
  (Real.exp (-(l*H)) * H^(j-1))

theorem probe_lower {j l H : ℝ} (hj : 1 ≤ j) (hl : 0 < l) (hh : 0 < H)
    (lo : 1 ≤ l*H) (hi : l*H ≤ 2) : 1 ≤ probeWeight j l H := by
  have e : 1 ≤ Real.exp 2 * Real.exp (-(l*H)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have w := Real.one_le_rpow lo (sub_nonneg.mpr hj)
  rw [Real.mul_rpow hl.le hh.le] at w
  exact (one_le_mul_of_one_le_of_one_le e w).trans_eq (by unfold probeWeight; ring)

theorem probe_power {B : ℝ} (hb : 0 < B) (d j : ℝ) (n : ℕ) :
    probe B n ^ (j-1) * probe B n ^ (1-(d+j)) =
      B^d * ((2:ℝ)^(-d))^n := by
  have hp : 0 < probe B n := by unfold probe; positivity
  rw [← Real.rpow_add hp,show j-1+(1-(d+j)) = -d by ring,probe,
    Real.div_rpow (by positivity) hb.le,Real.rpow_neg hb.le,div_inv_eq_mul,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),mul_comm]

/-- A geometric budget for nonnegative observations. Each location
need only be covered by a single observation, selected pointwise. -/
theorem covered_budget {S : Type*} [MeasurableSpace S] {W : Measure S}
    {f : S → ℝ} {u : ℕ → S → ℝ} {A q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hf : 0 ≤ᵐ[W] f) (mf : AEStronglyMeasurable f W)
    (hu : ∀ n, 0 ≤ᵐ[W] u n) (iu : ∀ n, Integrable (u n) W)
    (cover : ∀ᵐ z ∂W, ∃ n, f z ≤ u n z)
    (cost : ∀ n, (∫ z, u n z ∂W) ≤ A * q^n) :
    Integrable f W ∧ (∫ z, f z ∂W) ≤ A * (1-q)⁻¹ := by
  have lim : (∫⁻ z, ENNReal.ofReal (f z) ∂W) ≤ ENNReal.ofReal (A * (1-q)⁻¹) := by
    calc
      _ ≤ ∫⁻ z, ∑' n, ENNReal.ofReal (u n z) ∂W := by
        apply lintegral_mono_ae
        filter_upwards [cover] with z hz
        obtain ⟨n,hn⟩ := hz
        exact (ENNReal.ofReal_le_ofReal hn).trans (le_tsum (fun i => ENNReal.ofReal (u i z)) n)
      _ = ∑' n, ∫⁻ z, ENNReal.ofReal (u n z) ∂W :=
        lintegral_tsum fun n => (iu n).aemeasurable.ennreal_ofReal
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (A * q^n) := by
        refine tsum_le_tsum fun n => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (iu n) (hu n)]
        exact ENNReal.ofReal_le_ofReal (cost n)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg ha (pow_nonneg hq n))
          ((summable_geometric_of_lt_one hq hq').mul_left A),tsum_mul_left,
          tsum_geometric_of_lt_one hq hq']
  have i : Integrable f W := ⟨mf,(hasFiniteIntegral_iff_ofReal hf).mpr
    (lim.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i hf] at lim
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff (by have := sub_pos.mpr hq'; positivity)).mp lim⟩

def tilted {S : Type*} (H f : S → ℝ) (j l : ℝ) (z : S) :=
  Real.exp (-(l*H z)) * H z ^ (j-1) * f z ^ j

/-- For W = H/|G| on the near region and f = |G| y/H, the tilted
integral is |G|^(j-1) times the Laplace integral of the density power.
The stopped exponential estimate is needed only at dyadic parameters. -/
theorem weighted_clock {S : Type*} [MeasurableSpace S] {W : Measure S}
    {H f : S → ℝ} {B K d j : ℝ} (hb : 0 < B) (hk : 0 ≤ K)
    (hd : 0 < d) (hj : 1 ≤ j) (hf : 0 ≤ᵐ[W] f) (mf : AEStronglyMeasurable f W)
    (support : ∀ᵐ z ∂W, H z ∈ Ioc 0 B)
    (exp : ∀ n, let l := probe B n
                Integrable (tilted H f j l) W ∧
                (∫ z, tilted H f j l z ∂W) ≤ K * l ^ (1-(d+j))) :
    Integrable (fun z => f z ^ j) W ∧
    (∫ z, f z ^ j ∂W) ≤ clockFactor d * B ^ d * K := by
  let u := fun n z => Real.exp 2 * probe B n ^ (j-1) * tilted H f j (probe B n) z
  have hp (n) : 0 < probe B n := by unfold probe; positivity
  have hn : ∀ n, 0 ≤ᵐ[W] u n := by
    intro n
    filter_upwards [hf,support] with z hz h
    change 0 ≤ f z at hz
    have hh : 0 < H z := h.1
    have := hp n
    unfold u tilted
    positivity
  have iq : (2:ℝ)^(-d) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hs : 0 ≤ᵐ[W] fun z => f z ^ j := hf.mono fun z hz => Real.rpow_nonneg hz _
  have hs' : AEStronglyMeasurable (fun z => f z ^ j) W :=
    (mf.aemeasurable.pow_const j).aestronglyMeasurable
  rw [clockFactor,show Real.exp 2 * (1 - (2:ℝ)^(-d))⁻¹ * B^d * K =
    Real.exp 2 * B^d * K * (1 - (2:ℝ)^(-d))⁻¹ by ring]
  refine covered_budget (by positivity) (by positivity) iq hs hs' hn
    (fun n => (exp n).1.const_mul _) ?_ ?_
  · filter_upwards [hs,support] with z hz h
    obtain ⟨n,h₁,h₂⟩ := probe_cover h.1 h.2
    refine ⟨n,?_⟩
    exact (le_mul_of_one_le_left hz (probe_lower hj (hp n) h.1 h₁ h₂)).trans_eq
      (by unfold u tilted probeWeight; ring)
  intro n
  unfold u
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (exp n).2 (by have := hp n; positivity :
    0 ≤ Real.exp 2 * probe B n ^ (j-1))).trans_eq ?_
  rw [show Real.exp 2 * probe B n ^ (j-1) * (K * probe B n ^ (1-(d+j))) =
    Real.exp 2 * K * (probe B n ^ (j-1) * probe B n ^ (1-(d+j))) by ring,
    probe_power hb]
  ring

end Unified.Local18
