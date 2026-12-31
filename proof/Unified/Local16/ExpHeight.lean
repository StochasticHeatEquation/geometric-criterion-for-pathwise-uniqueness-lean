import Unified.Local16.ExpSupport

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

def heightCost (c : Control a) (d b R q : ℝ) :=
  c.K * (Real.exp c.K * (b * heatKernel (d/3) 0)) * (R * Real.exp c.K)^q

theorem heightCost_nn (c : Control a) (d q : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ R) :
    0 ≤ c.heightCost d b R q := by
  have hk := (abs_nonneg _).trans (c.bounded 0)
  have hp := heatKernel_nonneg (d/3) 0
  unfold heightCost
  positivity

theorem high_power {x n y : ℝ} (hn : 0 < n) (hx : n < x) (hq : 1 ≤ q) (hy : x ≤ y) :
    x ≤ n^(1-q) * y^q := by
  have h := hn.trans hx
  calc
    x = x^(1-q) * x^q := by rw [← Real.rpow_add h,sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos hn hx.le (sub_nonpos.mpr hq))
      (Real.rpow_le_rpow h.le hy (zero_le_one.trans hq)) (Real.rpow_nonneg h.le _)
      (Real.rpow_nonneg hn.le _)

omit m in
theorem Profile.missed_bound (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 ≤ q) (hs : Function.support c.A ⊆ S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (u : Paths.Field Ω) (ω : Ω) {s : ℝ} (ht : s ∈ Ioo (0:ℝ) T) (x : ℝ) :
    ‖c.missed u g ω s x * (u s.toNNReal ω x : ℝ)‖ₑ ≤
      ENNReal.ofReal (c.heightCost d b R q * (c.N^(1-q) / c.δ)) *
        (c.weightedField d u ω (s,x)^q * S.indicator (fun _ => (1:ℝ≥0∞)) x) := by
  by_cases hx : x ∈ S
  · by_cases hz : c.N < (u s.toNNReal ω x : ℝ)
    · let v := (u s.toNNReal ω x : ℝ)
      let U := Weighted.w d (s,x) * (c.decay s.toNNReal * v)
      have hv : 0 ≤ v := NNReal.coe_nonneg _
      have hU : 0 ≤ U := mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (c.decay_pos _).le hv)
      have ht' := ht.2.le.trans_eq hδ
      have hi := c.decay_lower (s := s.toNNReal) (by rw [Real.coe_toNNReal _ ht.1.le]; exact ht')
      have hu : v ≤ R * Real.exp c.K * U :=
        (le_mul_of_one_le_left hv (one_le_mul_of_one_le_of_one_le
          (hw s ⟨ht.1.le,(ht.2.trans hT).le⟩ x hx) hi)).trans_eq (by unfold U; ring)
      have hp := high_power hN hz hq hu
      have hk := (abs_nonneg _).trans (c.bounded 0)
      have hb := h.bnn
      have h₀ := heatKernel_nonneg (d/3) 0
      have h₁ := c.duration
      have hf : |g x| ≤ b * heatKernel (d/3) 0 :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
          ((h.envelope x).trans (mul_le_mul_of_nonneg_left
            (heatKernel_le_at_zero (by linarith) x) hb)))
      have hm := c.multiplier_bound (show s ∈ Icc 0 c.δ from ⟨ht.1.le,ht'⟩) x
      rw [indicator_of_mem hx,mul_one,weightedField,ENNReal.ofReal_rpow_of_nonneg hU
        (zero_le_one.trans hq),← ENNReal.ofReal_mul (mul_nonneg (c.heightCost_nn d q hb hr)
          (by positivity)),Real.eNorm_eq_ofReal_abs,missed,ite_eq_left hz,expDt,expTest,
        abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos h₁,abs_mul,abs_of_nonneg hv]
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (c.bounded x) h₁.le)
        (mul_le_mul hm hf (abs_nonneg _) (Real.exp_pos _).le) (by positivity) (by positivity))
        hp hv (by positivity)).trans_eq
      rw [Real.mul_rpow (by positivity : 0 ≤ R * Real.exp c.K) hU]
      unfold heightCost U v
      ring
    · simp [missed,hz]
  · have ha : c.A x = 0 := not_ne_iff.mp fun he => hx (hs he)
    simp [missed,expDt,ha,hx]

end Unified.Local16.Control
